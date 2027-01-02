import MCSPAudit.XGain
namespace Audit.X7
open Packing Program Cut Repair Classical
open Spec (projects)
open Spec.Test (Data Column)

/-- A finite union bound. Repeated seeds are allowed. -/
theorem choose_seed {α β : Type} (seeds : List α) (tests : List β) (bad : α → β → Bool)
    (m : Nat) (small : tests.length*m < seeds.length)
    (pointwise : ∀ x ∈ tests, seeds.countP (fun s => bad s x) ≤ m) :
    ∃ c ∈ seeds, ∀ x ∈ tests, bad c x = false := by
  have count : seeds.countP (fun c => tests.any (bad c)) ≤ tests.length*m := by
    clear small
    induction tests with
    | nil => simp
    | cons x xs ih =>
      have a := pointwise x List.mem_cons_self
      have b := ih (fun y hy => pointwise y (List.mem_cons_of_mem _ hy))
      simp only [List.any_cons,List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm]
      exact Nat.le_trans (count_or seeds (fun c => bad c x) _) (Nat.add_le_add a b)
  have lt := Nat.lt_of_le_of_lt count small
  apply byContradiction
  intro no
  have e : seeds.countP (fun c => tests.any (bad c)) = seeds.length := by
    rw [List.countP_eq_length_filter,List.filter_eq_self.mpr]
    intro c hc
    apply byContradiction
    intro e
    have h := Bool.eq_false_iff.mpr e
    exact no ⟨c,hc,by simpa using h⟩
  omega

/-- The test list is a union of positives, local negative tests and pairs
witnessing a change. Tests and the reference function are seed-independent. -/
structure Checks (A tests : List Bits) (truth : Signal) (ids P : Row) (R r : Nat) : Prop where
  yes : ∀ x ∈ A, x ∈ tests ∧ truth x = true
  nearby : ∀ a ∈ A, ∀ b, dist ids a b ≤ R → (∀ i ∈ P, a i = b i) →
    (∀ i, i ∉ ids → a i = b i) → b ∉ A → b ∈ tests ∧ truth b = false
  change : ∀ v, Short ids r v → ∃ x ∈ tests, add x v ∈ tests ∧ truth (add x v) ≠ truth x

theorem single_short {ids : Row} (nd : ids.Nodup) {i : Nat} (hi : i ∈ ids)
    {r : Nat} (hr : 2 ≤ r) : Short ids r (unitMask i) := by
  refine ⟨?_,⟨i,hi,by simp [unitMask]⟩,?_⟩
  · intro j hj
    have eq : i = j := beq_iff_eq.mp hj
    exact eq ▸ hi
  · apply Nat.le_trans _ (show 1 ≤ r by omega)
    exact Nat.le_trans (counting ids _ _ (fun j _ e => beq_iff_eq.mpr (beq_iff_eq.mp e).symm)) (occ ids nd i)

theorem finite_randomized {Ω A tests : List Bits} {truth : Signal} {ids P : Row}
    {js : List Column} {D : Int} {o : Wire} {R b B r F j t h u m S : Nat}
    (seeds : List (List Binary))
    (bound : ∀ c ∈ seeds, c.length ≤ S)
    (err : ∀ x ∈ tests, seeds.countP (fun c => original o c x != truth x) ≤ m)
    (small : tests.length*m < seeds.length)
    (checks : Checks A tests truth ids P R r)
    (nd : ids.Nodup) (ne : ids ≠ []) (sub : Ω ⊆ A) (cap : A.length < 2^(b+1))
    (dom : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i, x i ≠ y i → i ∈ ids)
    (d : Data Ω ids js D) (big : 3 ≤ B) (pr : projects Ω ids (2*B+1))
    (rad : 2 ≤ R)
    (ok : ∀ c ∈ seeds, ∀ w : Guesses, (∀ i, (w i).src ∈ ids) →
      (prepared o (core o c) (advice w) B).flatMap addresses ⊆ ids)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < F^j) (pos : 1 ≤ F)
    (test : Threshold ids.length P.length b R B r F t h u D (Spec.mass js)) :
    2*ids.length+t < S := by
  obtain ⟨c,hc,pass⟩ := choose_seed seeds tests (fun c x => original o c x != truth x) m small err
  have same (x) (hx : x ∈ tests) : original o c x = truth x := by simpa using pass x hx
  have witness (v) (hv : Short ids r v) : ∃ x, original o c (add x v) ≠ original o c x := by
    obtain ⟨x,hx,ha,e⟩ := checks.change v hv
    exact ⟨x,by rwa [same _ ha,same _ hx]⟩
  have used : ∀ i ∈ ids, ∃ a b, (∀ j, j ≠ i → a j = b j) ∧ original o c a ≠ original o c b := by
    intro i hi
    obtain ⟨x,e⟩ := witness _ (single_short nd hi hr)
    exact ⟨_,_,fun j hj => by simp only [add,unitMask,beq_eq_false_iff_ne.mpr hj.symm,Bool.xor_false],e⟩
  have accept (x) (hx : x ∈ Ω) : original o c x = true :=
    (same x (checks.yes x (sub hx)).1).trans (checks.yes x (sub hx)).2
  have near : ShortLocal A ids P R (fun x => original o c x = true) := by
    constructor
    intro a ha y l ep fix ok
    apply byContradiction
    intro out
    obtain ⟨hy,e⟩ := checks.nearby a ha y l ep fix out
    rw [same _ hy,e] at ok; contradiction
  have fair := balanced_of_rich Ω ids d.uniform (by
    intro i hi
    have full := pr [i] (by simp [hi]) (by simp)
    obtain ⟨x,hx,p⟩ := full (fun _ => false)
    obtain ⟨y,hy,q⟩ := full (fun _ => true)
    exact ⟨x,hx,y,hy,by rw [← p _ List.mem_cons_self,← q _ List.mem_cons_self]; simp⟩)
  obtain ⟨x,hx,_⟩ := pr [] (by simp) (by simp) zero
  have sample := (source_expectation o c Ω A ids P R b (List.length_pos_of_mem hx)
    nd used dom fair sub accept near cap).2.2.1
  exact Nat.lt_of_lt_of_le (source_above_two sample d ne big pr rad (ok c hc) witness
    hr le power pos test) (bound _ hc)
end Audit.X7
