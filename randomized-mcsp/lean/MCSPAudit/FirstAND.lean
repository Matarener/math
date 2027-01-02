import MCSPAudit.Formal

namespace Audit.Repair
open Cut Program Classical
open Guards (Pair Independent tests loss)

def Full (Ω : List Bits) (js : List Nat) := ∀ x : Bits, ∃ y ∈ Ω, EqOn x y js

theorem full_left {Ω : List Bits} {a b : List Nat} (h : Full Ω (a++b)) :
    Full Ω a ∧ Full Ω b := by
  constructor <;> intro x <;> obtain ⟨y,hy,e⟩ := h x
  · exact ⟨y,hy,((eq_cat ..).mp e).1⟩
  · exact ⟨y,hy,((eq_cat ..).mp e).2⟩

theorem formal_local (x y : Bits) (t : Raw) (e : EqOn x y (coords t)) :
    (formal t).eval x = (formal t).eval y := by
  induction t with
  | reg j => simp [formal,View.eval,Side.eval,Side.row,Side.bias,parity,e j List.mem_cons_self]
  | stop b =>
    cases h : b.guess with
    | none => simp [formal,h,View.eval,Marked.eval,Path.out]
    | some w =>
      simp only [formal,h,View.eval,signed_val]
      simp [Side.eval,Side.row,Side.bias,parity,e w.src (by simp [coords,h])]
  | node i g l r il ir =>
    obtain ⟨hl,hr⟩ := (eq_cat x y (coords l) (coords r)).mp e
    rw [formal,join_val,join_val,il hl,ir hr]

def Genuine (s t : Side) :=
  (¬ ∀ y, (s.eval y && t.eval y) = false) ∧
  (¬ ∀ y, (s.eval y && t.eval y) = s.eval y) ∧
  (¬ ∀ y, (s.eval y && t.eval y) = t.eval y)

theorem genuine (k : Bool) (s t : Side) (h : mass (flatPair k s t).1 ≠ 0) :
    k = true ∧ Genuine s t := by
  unfold flatPair at h
  split at h
  next hk =>
    split at h
    · exact False.elim (h rfl)
    next h0 =>
      split at h
      · exact False.elim (h rfl)
      next h1 =>
        split at h
        · exact False.elim (h rfl)
        next h2 => exact ⟨hk,h0,h1,h2⟩
  · exact False.elim (h rfl)

theorem hit_info (g : Op) (a b : View) (z : Pair) (hz : z ∈ here g a b) :
    ∃ l r, a = .flat l ∧ b = .flat r ∧
      z = (Cut.signed l g.left.sign,Cut.signed r g.right.sign) ∧
      g.isAnd = true ∧ Genuine z.1 z.2 := by
  cases a with
  | active => simp [here] at hz
  | flat l =>
    cases b with
    | active => simp [here] at hz
    | flat r =>
      rw [here] at hz
      split at hz
      · contradiction
      next ne =>
        obtain rfl := List.mem_singleton.mp hz
        rw [joinV,flip_mass] at ne
        exact ⟨l,r,rfl,rfl,rfl,genuine _ _ _ ne⟩

theorem indep {Ω : List Bits} {s t : Side} (gen : Genuine s t)
    (reach : ∀ x, ∃ y ∈ Ω, s.eval x = s.eval y ∧ t.eval x = t.eval y) :
    Independent Ω [s,t] := by
  unfold Genuine at gen
  simp only [not_forall] at gen
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := gen
  obtain ⟨u,hu,eu,fu⟩ := reach a
  obtain ⟨v,hv,ev,fv⟩ := reach b
  obtain ⟨w,hw,ew,fw⟩ := reach c
  rw [eu,fu] at ha
  rw [ev,fv] at hb
  rw [ew,fw] at hc
  have a11 : s.eval u = true ∧ t.eval u = true := by
    cases e : s.eval u <;> cases f : t.eval u <;> simp_all only [Bool.true_and,Bool.false_and] <;> grind
  have b10 : t.eval v = false := by
    cases e : t.eval v <;> simp [e] at *
  have c01 : s.eval w = false ∧ t.eval w = true := by
    cases e : s.eval w <;> cases f : t.eval w <;> simp [e,f] at *
  exact ⟨⟨u,hu,w,hw,by simp [a11.2,c01.2],by simp [a11.1,c01.1]⟩,
    ⟨u,hu,v,hv,by simp,by simp [a11.2,b10]⟩,trivial⟩

theorem pairs_independent (Ω : List Bits) (t : Raw) (h : Full Ω (coords t)) :
    ∀ z ∈ pairs t, Independent Ω [z.1,z.2] := by
  induction t with
  | reg | stop => simp [pairs]
  | node i g l r il ir =>
    rw [coords] at h
    obtain ⟨hl,hr⟩ := full_left h
    intro z hz
    simp only [pairs,List.mem_append] at hz
    rcases hz with (a|b)|c
    · obtain ⟨s,t,es,et,rfl,_,gen⟩ := hit_info g _ _ _ a
      apply indep gen
      intro x
      obtain ⟨y,hy,e⟩ := h x
      obtain ⟨el,er⟩ := (eq_cat ..).mp e
      have l0 := formal_local x y l el
      have r0 := formal_local x y r er
      rw [es,View.eval,View.eval] at l0
      rw [et,View.eval,View.eval] at r0
      exact ⟨y,hy,by simp [l0,r0]⟩
    · exact il hl z b
    · exact ir hr z c

theorem clean (x : Bits) (t : Raw) (s : Side) (h : formal t = .flat s)
    (e : bad x t = 0) : s.eval x = t.eval x x x := by
  have a := (no_change x t).2 s h e
  have b := (faithful x t).2.2 x
  change (actual x t).eval x = _ at b
  rw [a] at b
  exact b

theorem and_loss (g : Op) (he : g.isAnd = true) (a b c d : Bool) :
    (((((a ^^ g.left.sign) ^^ (c ^^ g.left.sign)) ^^
       ((b ^^ g.right.sign) ^^ (d ^^ g.right.sign))) &&
     (((a ^^ g.left.sign) && (b ^^ g.right.sign)) ==
       ((c ^^ g.left.sign) && (d ^^ g.right.sign)))).toNat) = lost g a b c d := by
  simp only [lost,applyGate,logic,he,if_true]
  cases g.left.sign <;> cases g.right.sign <;> cases g.neg <;>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem test_append (a b : List Pair) (x y : Bits) :
    tests (a ++ b) x y = tests a x y + tests b x y := by
  induction a <;> simp_all [tests,Nat.add_assoc]

theorem spoil_tree (t : Raw) (x y : Bits) :
    tests (pairs t) x y ≤ losses.tree x y x y t + bad x t + bad y t := by
  induction t with
  | reg | stop => exact Nat.zero_le _
  | node i g l r il ir =>
    rw [pairs,test_append,test_append,Meter.tree,bad_node,bad_node]
    by_cases h : here g (formal l) (formal r) = []
    · rw [h,tests]; omega
    · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨s,t,es,et,ez,hk,_⟩ := hit_info g _ _ _ hz
      have one : here g (formal l) (formal r) = [z] := by
        rw [es,et,here] at hz ⊢
        split at hz <;> simp_all
      have left := original_count x l
      have right := original_count x r
      rw [es,mass] at left
      rw [et,mass] at right
      have al : pairs l = [] := List.length_eq_zero_iff.mp (by omega)
      have ar : pairs r = [] := List.length_eq_zero_iff.mp (by omega)
      simp only [one,al,ar,tests]
      by_cases err : bad x l + bad x r + bad y l + bad y r = 0
      · have sameLoss : (loss z x y).toNat =
            losses.gate g (l.eval x x x) (r.eval x x x) (l.eval y y y) (r.eval y y y) := by
          rw [ez]
          simp only [loss,Cut.signed_val,clean x l s es (by omega),clean x r t et (by omega),
            clean y l s es (by omega),clean y r t et (by omega)]
          exact and_loss g hk _ _ _ _
        omega
      · have cap : (loss z x y).toNat ≤ 1 := by cases loss z x y <;> decide
        omega
end Audit.Repair
