import MCSPAudit.Collect
/-! Charge an error at a first marked AND only on pairs on which the
formal loss actually occurs. Given either draw the probability is at most
one half. No independence of the repair event and that draw is needed. -/
namespace Audit.Repair
open Cut Program
open Guards (Pair Uniform Independent tests loss pairSum add_total add_pairs zero_total)

theorem total_le (Ω : List Bits) (a b : Bits → Nat) (h : ∀ x, a x ≤ b x) :
    total Ω a ≤ total Ω b := by
  induction Ω with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

theorem pairs_le (Ω : List Bits) (a b : Bits → Bits → Nat) (h : ∀ x y, a x y ≤ b x y) :
    pairSum Ω a ≤ pairSum Ω b :=
  total_le _ _ _ (fun x => total_le _ _ _ (h x))

theorem exchange_sum (xs ys : List Bits) (f : Bits → Bits → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total] <;>
      exact (zero_total ys).symm
  | cons x xs ih =>
    change total ys (f x) + total xs (fun z => total ys (f z)) =
      total ys (fun y => f x y + total xs (fun z => f z y))
    rw [ih,add_total]

theorem swap_sum (Ω : List Bits) (f : Bits → Bits → Nat) :
    pairSum Ω (fun x y => f y x) = pairSum Ω f := (exchange_sum Ω Ω f).symm

theorem symmetry (z : Pair) (x y : Bits) :
    (loss z x y).toNat = (loss z y x).toNat := by
  rw [Guards.truth,Guards.truth,Nat.add_comm,Nat.mul_comm (Guards.edge z x).toNat,
    Nat.mul_comm (Guards.corner z x).toNat]

theorem conditional {Ω : List Bits} (hu : Uniform Ω) (z : Pair)
    (hi : Independent Ω [z.1,z.2]) (x : Bits) :
    2*Ω.countP (loss z x) ≤ Ω.length := by
  have inj : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide
  have hm := Guards.mass hu hi
  have rule (y : Bits) := Guards.truth z x y
  cases a : z.1.eval x <;> cases b : z.2.eval x
  · have h : loss z x = Guards.edge z := by
      funext y
      have e := rule y
      simp [Guards.corner,Guards.edge,a,b] at e
      exact inj _ _ e
    rw [h]; omega
  · have h : loss z x = Guards.corner z := by
      funext y
      have e := rule y
      simp [Guards.corner,Guards.edge,a,b] at e
      exact inj _ _ e
    rw [h]; omega
  · have h : loss z x = Guards.corner z := by
      funext y
      have e := rule y
      simp [Guards.corner,Guards.edge,a,b] at e
      exact inj _ _ e
    rw [h]; omega
  · have h : Ω.countP (loss z x) = 0 := by
      apply List.countP_eq_zero.mpr
      intro y _ e
      have h := rule y
      simp [Guards.corner,Guards.edge,a,b,e] at h
    rw [h]; omega

def charge (z : Pair) (d : Bits → Nat) (x y : Bits) := (loss z x y).toNat * d x

theorem charge_cap {Ω : List Bits} (hu : Uniform Ω) (z : Pair)
    (hi : Independent Ω [z.1,z.2]) (d : Bits → Nat) :
    2*pairSum Ω (charge z d) ≤ Ω.length * total Ω d := by
  have aux (xs : List Bits) :
      2*total xs (fun x => total Ω (charge z d x)) ≤ Ω.length * total xs d := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      have h : total Ω (charge z d x) = Ω.countP (loss z x) * d x := Guards.factor ..
      have e := Nat.mul_le_mul_right (d x) (conditional hu z hi x)
      rw [Nat.mul_assoc,← h] at e
      change 2*(total Ω (charge z d x) + total xs (fun a => total Ω (charge z d a))) ≤
        Ω.length*(d x + total xs d)
      rw [Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add e ih
  exact aux Ω

def actualL (t : Raw) (x y : Bits) := losses.tree x y x y t
def debt (t : Raw) (x : Bits) := bad x t

theorem one_pair_bound {Ω : List Bits} (hu : Uniform Ω) (t : Raw)
    (z : Pair) (only : pairs t = [z]) (hi : Independent Ω [z.1,z.2]) :
    pairSum Ω (tests (pairs t)) ≤ pairSum Ω (actualL t) + Ω.length * total Ω (debt t) := by
  let f := charge z (debt t)
  have point (x y : Bits) :
      tests (pairs t) x y ≤ actualL t x y + f x y + f y x := by
    have h := spoil_tree t x y
    unfold actualL f charge debt
    rw [symmetry z y x]
    simp only [only,tests] at h ⊢
    cases ev : loss z x y <;> simp [ev] at h ⊢ <;> omega
  have low := pairs_le Ω _ _ point
  rw [add_pairs,add_pairs,swap_sum Ω f] at low
  have upper : 2*pairSum Ω f ≤ Ω.length * total Ω (debt t) := charge_cap hu _ hi _
  omega

theorem tree_average {Ω : List Bits} (hu : Uniform Ω) (t : Raw)
    (hi : ∀ z ∈ pairs t, Independent Ω [z.1,z.2]) :
    pairSum Ω (tests (pairs t)) ≤ pairSum Ω (actualL t) + Ω.length * total Ω (debt t) := by
  induction t with
  | reg | stop =>
    have : pairSum Ω (tests []) = 0 := by simp [tests,pairSum,zero_total]
    simp [pairs,this]
  | node i g l r il ir =>
    by_cases hh : here g (formal l) (formal r) = []
    · have e : pairs (.node i g l r) = pairs l ++ pairs r := by simp [pairs,hh]
      rw [e] at hi ⊢
      have a := il (fun z hz => hi z (List.mem_append_left _ hz))
      have b := ir (fun z hz => hi z (List.mem_append_right _ hz))
      have le := pairs_le Ω (fun x y => actualL l x y + actualL r x y)
        (actualL (.node i g l r)) (by
          intro x y
          unfold actualL
          simp only [Meter.tree]; omega)
      have eq : tests (pairs l ++ pairs r) =
          fun x y => tests (pairs l) x y + tests (pairs r) x y := by
        funext x y; exact test_append ..
      have dd : debt (.node i g l r) = fun x => debt l x + debt r x := by
        funext x; exact bad_node ..
      rw [add_pairs] at le
      rw [eq,add_pairs,dd,add_total,Nat.mul_add]
      omega
    · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hh
      obtain ⟨s,t,es,et,_,_,_⟩ := hit_info g _ _ _ hz
      have one : here g (formal l) (formal r) = [z] := by
        rw [es,et,here] at hz ⊢
        split at hz <;> simp_all
      have left := original_count (fun _ => false) l
      have right := original_count (fun _ => false) r
      rw [es,mass] at left
      rw [et,mass] at right
      have al : pairs l = [] := List.length_eq_zero_iff.mp (by omega)
      have ar : pairs r = [] := List.length_eq_zero_iff.mp (by omega)
      have only : pairs (.node i g l r) = [z] := by simp [pairs,one,al,ar]
      exact one_pair_bound hu _ z only (hi _ (by rw [only]; simp))
end Audit.Repair
