import MCSPAudit.SAChecks
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

abbrev Seed := Wire × List Binary
def eval (s : Seed) := original s.1 s.2
def good (truth : Signal) (tests : List Bits) (s : Seed) :=
  !(tests.any fun x => eval s x != truth x)
def keep (truth : Signal) (tests : List Bits) (seeds : List Seed) :=
  seeds.filter (good truth tests)

theorem kept {s : Seed} {tests : List Bits} {seeds : List Seed} :
    s ∈ keep truth tests seeds ↔ s ∈ seeds ∧ ∀ x ∈ tests, eval s x = truth x := by
  simp [keep,good]

theorem kept_bound {m : Nat} (seeds : List Seed) (tests : List Bits)
    (err : ∀ x ∈ tests, seeds.countP (fun s => eval s x != truth x) ≤ m) :
    seeds.length ≤ (keep truth tests seeds).length + tests.length*m := by
  let bad := fun (xs : List Bits) (s : Seed) => xs.any (fun x => eval s x != truth x)
  have union : seeds.countP (bad tests) ≤ tests.length*m := by
    induction tests with
    | nil => simp [bad]
    | cons x xs ih =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.le_trans (count_or seeds _ (bad xs)) (Nat.add_le_add
        (err x List.mem_cons_self) (ih (fun y hy => err y (List.mem_cons_of_mem _ hy))))
  have e : seeds.countP (bad tests) + seeds.countP (fun s => !(bad tests s)) = seeds.length := by
    clear union err
    induction seeds with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons,List.length_cons]
      cases bad tests x <;> simp <;> omega
  unfold keep
  rw [← List.countP_eq_length_filter]
  change _ ≤ seeds.countP (fun s => !(bad tests s)) + _
  omega

/-- Every event has its original frequency after restricting the coins.
The identity is unnormalised and applies even to repeated seeds. -/
theorem independent {α : Type} (seeds : List α) (ok : α → Bool)
    (Ω : List Bits) (event : Bits → Bool) :
    ((seeds.filter ok).flatMap (fun _ => Ω)).countP event =
      (seeds.filter ok).length * Ω.countP event := by
  generalize seeds.filter ok = l
  induction l with
  | nil => simp
  | cons s l ih => simp only [List.flatMap_cons,List.countP_append,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem unchanged {tests : List Bits} (h : ∀ x ∈ Ω, x ∈ tests ∧ truth x = true)
    {seeds : List Seed} {s} (hs : s ∈ keep truth tests seeds) :
    Ω.filter (eval s) = Ω := by
  apply List.filter_eq_self.mpr
  intro x hx
  exact ((kept.mp hs).2 x (h x hx).1).trans (h x hx).2

theorem fixed {tests : List Bits} {seeds : List Seed} {s}
    (hs : s ∈ keep truth tests seeds) (checks : Checks A tests truth ids P R r)
    (nd : ids.Nodup) (sub : Ω ⊆ A) (cap : A.length < 2^(b+1))
    (dom : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i, x i ≠ y i → i ∈ ids)
    (u : Uniform Ω) {w} (pr : Spec.projects Ω ids w) (pos : 0 < w) (hr : 2 ≤ r) :
    Ω.filter (eval s) = Ω ∧ Uniform (Ω.filter (eval s)) ∧
    Sample Ω A s.1 (core s.1 s.2) ids P R b ∧
    ∀ v, Short ids r v → ∃ x, eval s (add x v) ≠ eval s x := by
  have same := (kept.mp hs).2
  have eq := unchanged (fun x hx => checks.yes x (sub hx)) hs
  have witness (v) (hv : Short ids r v) : ∃ x, eval s (add x v) ≠ eval s x := by
    obtain ⟨x,hx,ha,e⟩ := checks.change v hv
    exact ⟨x,by rwa [same _ ha,same _ hx]⟩
  have used : ∀ i ∈ ids, ∃ a b, (∀ j, j ≠ i → a j = b j) ∧ eval s a ≠ eval s b := by
    intro i hi
    obtain ⟨x,e⟩ := witness _ (single_short nd hi hr)
    exact ⟨_,_,fun j hj => by simp only [add,unitMask,beq_eq_false_iff_ne.mpr hj.symm,Bool.xor_false],e⟩
  have near : ShortLocal A ids P R (fun x => eval s x = true) := by
    constructor
    intro a ha y l ep fix ok
    apply byContradiction
    intro out
    obtain ⟨hy,e⟩ := checks.nearby a ha y l ep fix out
    rw [same _ hy,e] at ok; contradiction
  have fair := balanced_of_rich Ω ids u (by
    intro i hi
    have full := pr [i] (by simp [hi]) (by simp; omega)
    obtain ⟨x,hx,p⟩ := full (fun _ => false)
    obtain ⟨y,hy,q⟩ := full (fun _ => true)
    exact ⟨x,hx,y,hy,by rw [← p _ List.mem_cons_self,← q _ List.mem_cons_self]; simp⟩)
  obtain ⟨x,hx,_⟩ := pr [] (by simp) (by simp) zero
  have accept := List.filter_eq_self.mp eq
  exact ⟨eq,by rwa [eq],(source_expectation s.1 s.2 Ω A ids P R b (List.length_pos_of_mem hx)
    nd used dom fair sub accept near cap).2.2.1,witness⟩

end Audit.Sampling
