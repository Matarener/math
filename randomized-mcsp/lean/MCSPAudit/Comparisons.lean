import MCSPAudit.FirstAND

namespace Audit.Repair
open Cut Program Classical
open Guards (Uniform Independent exact_mass pass factor)

def differs (s : Side) (w : Wire) (x : Bits) := s.eval x ^^ w.read x

noncomputable def nonid (s : Side) (w : Wire) : Nat :=
  if ∀ y, s.eval y = w.read y then 0 else 1

noncomputable def orig (p : Piece) : Nat :=
  match formal p.1,p.2.guess with
  | .flat s,some w => nonid s w
  | _,_ => 0

noncomputable def failAt (p : Piece) (x : Bits) : Nat :=
  match formal p.1,p.2.guess with
  | .flat s,some w => (differs s w x).toNat
  | _,_ => 0

def addresses (p : Piece) :=
  coords p.1 ++ match p.2.guess with
    | none => []
    | some w => [w.src]

theorem half_fail {Ω : List Bits} (hu : Uniform Ω) (s : Side) (w : Wire)
    (e : ∃ y ∈ Ω, differs s w y = true) :
    Ω.length ≤ 2*total Ω (fun x => (differs s w x).toNat) := by
  obtain ⟨y,hy,ey⟩ := e
  have key : total Ω (fun x => (differs s w x).toNat) = Ω.countP (differs s w) := by
    simpa using factor Ω (differs s w) 1
  rw [key]
  by_cases h : ∃ z ∈ Ω, differs s w z = false
  · obtain ⟨z,hz,ez⟩ := h
    let v := Side.add s (Cut.signed (.var w.src) w.sign)
    have hv (a : Bits) : v.eval a = differs s w a := by
      have p : ∀ t r : Side, (Side.add t r).eval a = (t.eval a ^^ r.eval a) := by
        intro t r
        simp [Side.eval,Side.row,Side.bias,Bool.xor_comm,Bool.xor_left_comm]
      unfold v
      rw [p,Cut.signed_val]
      simp [differs,Side.eval,Side.row,Side.bias,parity,Wire.read]
    have hi : Independent Ω [v] :=
      ⟨⟨y,hy,z,hz,by simp,by rw [hv,hv,ey,ez]; decide⟩,trivial⟩
    have eq : pass [v] = differs s w := by funext a; simp [pass,hv]
    have mass := exact_mass hu hi
    rw [eq] at mass
    exact Nat.le_of_eq mass.symm
  · have all : ∀ x ∈ Ω, differs s w x = true := by
      intro x hx
      cases hx' : differs s w x
      · exact False.elim (h ⟨x,hx,hx'⟩)
      · rfl
    have := List.countP_eq_length.mpr all
    omega

theorem fails_often (Ω : List Bits) (hu : Uniform Ω) (p : Piece)
    (full : Full Ω (addresses p)) :
    Ω.length * orig p ≤ 2 * total Ω (failAt p) := by
  unfold orig
  cases e : formal p.1 with
  | active => simp
  | flat s =>
    cases h : p.2.guess with
    | none => simp
    | some w =>
      have ff : failAt p = fun x => (differs s w x).toNat := by funext x; simp [failAt,e,h]
      rw [ff]
      simp only [nonid]
      split
      · simp
      next ne =>
        rw [Nat.mul_one]
        simp only [not_forall] at ne
        obtain ⟨x,nx⟩ := ne
        obtain ⟨y,hy,eq⟩ := full x
        simp only [addresses,h] at eq
        obtain ⟨a,b⟩ := (eq_cat ..).mp eq
        have es := formal_local _ _ _ a
        rw [e,View.eval,View.eval] at es
        have ew : w.read x = w.read y := by simp [Wire.read,b w.src List.mem_cons_self]
        apply half_fail hu
        refine ⟨y,hy,?_⟩
        rw [differs,← es,← ew]
        simpa using nx

theorem fails_paid (p : Piece) (x : Bits) (sat : p.1.eval x x x = p.2.val x x) :
    failAt p x ≤ bad x p.1 + err x p.2 := by
  unfold failAt
  cases e : formal p.1 with
  | active => exact Nat.zero_le _
  | flat s =>
    cases h : p.2.guess with
    | none => exact Nat.zero_le _
    | some w =>
      have cap : (differs s w x).toNat ≤ 1 := by cases differs s w x <;> decide
      change (differs s w x).toNat ≤ _
      by_cases z : bad x p.1 = 0
      · have a := (clean _ _ _ e z).trans sat
        rw [Link.self] at a
        by_cases c : w.read x = p.2.truth x
        · simp [differs,a,c]
        · simpa [z,err,h,c] using cap
      · omega

noncomputable def singleCmp (x : Bits) (p : Piece) :=
  if needed x (emit x p) then (emit x p).comparisons else 0

/-- A repaired flat component is still the original flat component.
If its original target was an identity, the target cannot be erroneous.
This removes the additional 3 U_X term in the comparison count. -/
theorem cmp_paid (p : Piece) (x : Bits) (sat : p.1.eval x x x = p.2.val x x) :
    singleCmp x p ≤ pin p.2 + orig p := by
  unfold singleCmp emit
  change (if needed x (finish x p.2 (actual x p.1)) then
    (finish x p.2 (actual x p.1)).comparisons else 0) ≤ _
  cases a : actual x p.1 with
  | active => simp [finish,Part.comparisons]
  | flat s =>
    obtain ⟨e,cl⟩ := (no_change x p.1).1 s a
    cases h : p.2.guess with
    | none =>
      simp only [pin,h,finish,Part.comparisons]
      split <;> simp
    | some w =>
      have q : orig p = nonid s w := by simp [orig,e,h]
      rw [q,nonid]
      by_cases ident : ∀ z, s.eval z = w.read z
      · have eq := (clean _ _ _ e cl).trans sat
        rw [Link.self,ident x] at eq
        have hold : ∀ y, (finish x p.2 (.flat s)).holds x y := by
          intro y
          have tgt : p.2.target x = [w.src] := by simp [Link.target,h,eq]
          simp only [finish,Part.holds,tgt,parity,ident,Wire.read]
          cases w.sign <;> cases x w.src <;> cases y w.src <;> decide
        have skip : needed x (finish x p.2 (.flat s)) = false := by
          simp only [finish,needed] at *
          simp [hold]
        rw [skip]
        simp
      · simp only [ident,if_false,finish,Part.comparisons]
        split <;> omega
end Audit.Repair
