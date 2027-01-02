import MCSPAudit.XChecks
namespace Audit.X7
open Packing Program Classical

def strings (ids : Row) : Nat → Rows
  | 0 => [[]]
  | r+1 => [] :: ids.flatMap (fun i => (strings ids r).map (fun t => i::t))

theorem flat_size {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (sz : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,sz,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem string_size (ids : Row) (ne : ids ≠ []) (r : Nat) :
    (strings ids r).length ≤ (r+1)*ids.length^r := by
  have pos : 0 < ids.length := Nat.pos_of_ne_zero (fun e => ne (List.eq_nil_of_length_eq_zero e))
  induction r with
  | zero => simp [strings]
  | succ r ih =>
    rw [strings,List.length_cons,flat_size _ _ (strings ids r).length (by simp),
        Nat.mul_comm ids.length,Nat.pow_succ,Nat.succ_mul]
    have a := Nat.mul_le_mul_right ids.length ih
    have b := Nat.pow_pos pos (n := r+1)
    rw [Nat.pow_succ] at b
    rw [Nat.mul_assoc] at a
    omega

theorem string_in {ids t : Row} {r : Nat} (sub : t ⊆ ids) (le : t.length ≤ r) :
    t ∈ strings ids r := by
  induction r generalizing t with
  | zero =>
    have := List.eq_nil_of_length_eq_zero (by omega : t.length = 0)
    simp [strings,this]
  | succ r ih =>
    cases t with
    | nil => exact List.mem_cons_self
    | cons i t =>
      obtain ⟨u,v⟩ := List.cons_subset.mp sub
      rw [List.length_cons] at le
      rw [strings]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,u,
        List.mem_map.mpr ⟨t,ih v (by omega),rfl⟩⟩)

theorem mask_in {t : Row} (nd : t.Nodup) (i : Nat) :
    mask t i = true ↔ i ∈ t := by
  refine ⟨Col.coeff_mem,?_⟩
  induction t with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    intro m
    change ((i == a) ^^ mask t i) = true
    rcases List.mem_cons.mp m with e|e
    · subst a
      have h : mask t i = false := Bool.eq_false_iff.mpr (fun q => ne (Col.coeff_mem q))
      simp [h]
    · have k : i ≠ a := fun q => ne (q ▸ e)
      rw [beq_eq_false_iff_ne.mpr k,ih n e]; rfl

def ball (ids : Row) (r : Nat) := (strings ids r).map mask

theorem covers {ids : Row} (nd : ids.Nodup) {x : Bits} {r : Nat}
    (sub : supported ids x) (le : weight ids x ≤ r) : x ∈ ball ids r := by
  rw [weight,List.countP_eq_length_filter] at le
  refine List.mem_map.mpr ⟨ids.filter x,string_in List.filter_sublist.subset le,?_⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [mask_in (nd.filter _),List.mem_filter]
  exact ⟨And.right,fun h => ⟨sub _ h,h⟩⟩

def budgetTests (a N R r : Nat) := a*((R+1)*N^R) + (r+1)*N^r*2

theorem test_cover {ids P : Row} {A : List Bits} {truth : Signal} {R r : Nat}
    (nd : ids.Nodup) (ne : ids ≠ [])
    (yes : ∀ x ∈ A, truth x = true)
    (near : ShortLocal A ids P R (fun x => truth x = true))
    (change : ∀ v, Short ids r v → ∃ x, truth (add x v) ≠ truth x) :
    ∃ tests, Checks A tests truth ids P R r ∧
      tests.length ≤ budgetTests A.length ids.length R r := by
  have g (v : Bits) : ∃ x, Short ids r v → truth (add x v) ≠ truth x := by
    by_cases h : Short ids r v
    · obtain ⟨x,hx⟩ := change v h; exact ⟨x,fun _ => hx⟩
    · exact ⟨zero,fun z => (h z).elim⟩
  let f := fun v => choose (g v)
  let nearTests := A.flatMap (fun a => (ball ids R).map (add a))
  let pairs := (ball ids r).flatMap (fun v => [f v,add (f v) v])
  have included (a b : Bits) (ha : a ∈ A) (d : dist ids a b ≤ R)
      (same : ∀ i, i ∉ ids → a i = b i) : b ∈ nearTests := by
    have sub : supported ids (add a b) := by
      intro i hi
      exact byContradiction (fun h => by simp [add,same i h] at hi)
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨add a b,covers nd sub d,
      by funext i; simp [add]⟩⟩
  refine ⟨nearTests ++ pairs,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    exact ⟨List.mem_append_left _ (included x x hx (by simp [dist]) (fun _ _ => rfl)),yes x hx⟩
  · intro a ha b d p e out
    exact ⟨List.mem_append_left _ (included a b ha d e),
      Bool.eq_false_iff.mpr (fun h => out (near.step a ha b d p e h))⟩
  · intro v hv
    have m := covers nd hv.1 hv.2.2
    exact ⟨f v,List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,m,by simp⟩),
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,m,by simp⟩),choose_spec (g v) hv⟩
  · unfold nearTests pairs budgetTests
    rw [List.length_append,flat_size A _ (ball ids R).length (by simp),
        flat_size (ball ids r) _ 2 (by simp),ball,ball,List.length_map,List.length_map]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (string_size ids ne R))
      (Nat.mul_le_mul_right _ (string_size ids ne r))
end Audit.X7
