import MCSPAudit.Trees

/-! Unconditional gate charges, with no conditioning on the realized chain. -/
namespace Audit.Guards

def shift (y z x : Bits) : Bits := fun i => x i ^^ (y i ^^ z i)

/-- Uniformity on an affine coset, expressed on a list with multiplicities. -/
def Uniform (Ω : List Bits) :=
  ∀ y ∈ Ω, ∀ z ∈ Ω, (Ω.map (shift y z)).Perm Ω

theorem shift_parity (x y z : Bits) (r : Row) :
    parity (shift y z x) r = (parity x r ^^ (parity y r ^^ parity z r)) := by
  induction r with
  | nil => rfl
  | cons i t ih =>
    simp only [parity, shift, ih]
    have aux : ∀ a b c d e f : Bool,
      ((a ^^ (b ^^ c)) ^^ (d ^^ (e ^^ f))) = ((a ^^ d) ^^ ((b ^^ e) ^^ (c ^^ f))) := by decide
    exact aux _ _ _ _ _ _

theorem shift_side (x y z : Bits) (s : Side) :
    s.eval (shift y z x) = (s.eval x ^^ (s.eval y ^^ s.eval z)) := by
  simp only [Side.eval, shift_parity]
  have aux : ∀ a b c d : Bool,
    ((a ^^ (b ^^ c)) ^^ d) = ((a ^^ d) ^^ ((b ^^ d) ^^ (c ^^ d))) := by decide
  exact aux _ _ _ _

abbrev Tests := List Side
def pass (t : Tests) (x : Bits) := t.all (fun s => s.eval x)

def NewRow (Ω : List Bits) (s : Side) (t : Tests) :=
  ∃ y ∈ Ω, ∃ z ∈ Ω, (∀ a ∈ t, a.eval y = a.eval z) ∧ s.eval y ≠ s.eval z

def Independent (Ω : List Bits) : Tests → Prop
 | [] => True
 | s :: t => NewRow Ω s t ∧ Independent Ω t

def Ready (Ω : List Bits) (n : Nat) (t : Tests) :=
  ∃ u : Tests, u ⊆ t ∧ u.length = n ∧ Independent Ω u

theorem split (Ω : List Bits) (s : Side) (t : Tests) :
    Ω.countP (pass (s :: t)) + Ω.countP (fun x => !s.eval x && pass t x) =
    Ω.countP (pass t) := by
  induction Ω with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    have e : pass (s :: t) x = (s.eval x && pass t x) := rfl
    rw [e]
    cases s.eval x <;> cases pass t x <;> simp only [Bool.not_true, Bool.not_false,
      Bool.true_and, Bool.false_and, if_true, Bool.false_eq_true, if_false] <;> omega

theorem half {Ω : List Bits} (hu : Uniform Ω) {s : Side} {t : Tests}
    (h : NewRow Ω s t) :
    2 * Ω.countP (pass (s :: t)) = Ω.countP (pass t) := by
  obtain ⟨y,hy,z,hz,eq,ne⟩ := h
  have perm := (hu y hy z hz).countP_eq (pass (s :: t))
  rw [List.countP_map] at perm
  have e : pass (s :: t) ∘ shift y z = (fun x => !s.eval x && pass t x) := by
    funext x
    have all : pass t (shift y z x) = pass t x := by
      apply Bool.eq_iff_iff.mpr
      simp only [pass, List.all_eq_true]
      constructor
      · intro h a ha
        simpa [shift_side, eq a ha] using h a ha
      · intro h a ha
        simpa [shift_side, eq a ha] using h a ha
    change (s.eval (shift y z x) && pass t (shift y z x)) = _
    rw [all, shift_side]
    have step : ∀ a b c : Bool, b ≠ c → (a ^^ (b ^^ c)) = !a := by decide
    rw [step _ _ _ ne]
  rw [e] at perm
  have := split Ω s t
  omega

theorem exact_mass {Ω : List Bits} (hu : Uniform Ω) {t : Tests}
    (h : Independent Ω t) :
    2^t.length * Ω.countP (pass t) = Ω.length := by
  induction t with
  | nil => simp [pass, List.countP_eq_length]
  | cons s t ih =>
    obtain ⟨hn,hi⟩ := h
    rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc, half hu hn, ih hi]

theorem count_le {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = true → g x = true) : xs.countP f ≤ xs.countP g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun a ha => h a (by simp [ha]))
    have hx := h x (by simp)
    rw [List.countP_cons, List.countP_cons]
    split <;> split <;> first | omega | contradiction | grind

theorem minimum {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ k, P k → n ≤ k := by
  obtain ⟨n,h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ k, k < n ∧ P k
    · obtain ⟨k,hk,hp⟩ := e
      exact ih k hk hp
    · exact ⟨n,h,fun k hp => Nat.le_of_not_lt (fun hk => e ⟨k,hk,hp⟩)⟩

/-- The prefix length and the independent rows may depend on the anchor.
Take a shortest sufficient prefix ONCE before counting the charged anchors. -/
theorem gate_tail {Ω : List Bits} (hu : Uniform Ω) (fixed : Tests)
    (charge : Bits → Bool) (n : Nat)
    (h : ∀ x ∈ Ω, charge x = true →
      ∃ k, Ready Ω n (fixed.take k) ∧ pass (fixed.take k) x = true) :
    2^n * Ω.countP charge ≤ Ω.length := by
  by_cases he : ∃ k, Ready Ω n (fixed.take k)
  · obtain ⟨k,⟨u,sub,len,ind⟩,small⟩ := minimum he
    have hc : Ω.countP charge ≤ Ω.countP (pass u) := by
      apply count_le
      intro x hx ex
      obtain ⟨j,hj,ok⟩ := h x hx ex
      have ord := small j hj
      have sp : fixed.take k ⊆ fixed.take j := by
        have h0 := (List.take_prefix (l := fixed.take j) k).subset
        simpa [List.take_take, Nat.min_eq_left ord] using h0
      exact List.all_eq_true.mpr (fun a ha => (List.all_eq_true.mp ok) a (sp (sub ha)))
    have hm := exact_mass hu ind
    rw [len] at hm
    exact Nat.le_trans (Nat.mul_le_mul_left _ hc) (Nat.le_of_eq hm)
  · have e : Ω.countP charge = 0 := List.countP_eq_zero.mpr (by
      intro x hx ex
      obtain ⟨j,hj,_⟩ := h x hx ex
      exact he ⟨j,hj⟩)
    simp [e]


/-- Recompute marks after adding repairs. "first" nonaffine gates are
suppressed above a child carrying any mark. -/
inductive Region
 | leaf (original : Bool) (repair : Bits → Bool)
 | fork (original : Bool) (left right : Region)
namespace Region
def old : Region → Nat
 | .leaf b _ => b.toNat
 | .fork b l r => if l.old + r.old = 0 then b.toNat else l.old + r.old
def repaired (x : Bits) : Region → Nat
 | .leaf b e => (b || e x).toNat
 | .fork b l r => if repaired x l + repaired x r = 0 then b.toNat else repaired x l + repaired x r
def edits (x : Bits) : Region → Nat
 | .leaf _ e => (e x).toNat
 | .fork _ l r => edits x l + edits x r

theorem accounting (x : Bits) (r : Region) :
    r.old ≤ r.repaired x ∧ r.repaired x ≤ r.old + r.edits x := by
  induction r with
  | leaf b e => cases b <;> cases h : e x <;> simp [old, repaired, edits, h]
  | fork b l r il ir =>
    have bit : b.toNat ≤ 1 := by cases b <;> decide
    simp only [old, repaired, edits]
    split <;> split <;> constructor <;> omega
end Region

/-- Strict AND ancestors in bottom-to-top order. A region can include
the side branches of intervening XORs. -/
structure Frame where
  region : Region
  test : Side

def before (x : Option Bits) : List Frame → Tests
 | [] => []
 | f :: tail =>
   let k := match x with
     | none => f.region.old
     | some y => f.region.repaired y
   if k = 0 then f.test :: before x tail else []

theorem initial (x : Bits) (fs : List Frame) :
    before (some x) fs <+: before none fs := by
  induction fs with
  | nil => simp [before]
  | cons f fs ih =>
    have := (Region.accounting x f.region).1
    by_cases h : f.region.repaired x = 0
    · have e : f.region.old = 0 := by omega
      simp [before,h,e,ih]
    · simp [before,h]

structure Gate where
  ancestors : List Frame
  charged : Bits → Bool

/-- At each charged anchor the traversed segment is a prefix of the
repaired path. All its tests passed and four are independent there. -/
def Eligible (Ω : List Bits) (g : Gate) : Prop :=
  ∀ x ∈ Ω, g.charged x = true →
    ∃ u : Tests, u <+: before (some x) g.ancestors ∧ Ready Ω 4 u ∧ pass u x = true

theorem one_gate {Ω : List Bits} (hu : Uniform Ω) (g : Gate) (hg : Eligible Ω g) :
    16 * Ω.countP g.charged ≤ Ω.length := by
  apply gate_tail hu (before none g.ancestors) g.charged 4
  intro x hx hc
  obtain ⟨u,pre,h1,h2⟩ := hg x hx hc
  have e := List.prefix_iff_eq_take.mp (pre.trans (initial x g.ancestors))
  exact ⟨u.length, e ▸ h1, e ▸ h2⟩

def charges (gs : List Gate) (x : Bits) := gs.countP (fun g => g.charged x)

theorem exchange (Ω : List Bits) (g : Gate) (gs : List Gate) :
    (Ω.map (charges (g::gs))).sum = Ω.countP g.charged + (Ω.map (charges gs)).sum := by
  induction Ω with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, charges] at *
    omega

theorem all_gates {Ω : List Bits} (hu : Uniform Ω) (gs : List Gate)
    (ok : ∀ g ∈ gs, Eligible Ω g) :
    16 * (Ω.map (charges gs)).sum ≤ Ω.length * gs.length := by
  induction gs with
  | nil =>
    have : (Ω.map (charges [])).sum = 0 := by
      clear ok hu
      induction Ω <;> simp_all [charges]
    simp [this]
  | cons g gs ih =>
    have h := one_gate hu g (ok g (by simp))
    have i := ih (fun a ha => ok a (by simp [ha]))
    rw [exchange, List.length_cons, Nat.mul_succ]
    omega

end Audit.Guards
