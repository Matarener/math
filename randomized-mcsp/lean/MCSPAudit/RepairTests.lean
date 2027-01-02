import MCSPAudit.Pruning
/-! Finite sanity checks and counterexamples to dropping hypotheses. -/
namespace Audit.Repair.Checks
open Cut Program Cut.Examples

def z : Bits := fun _ => false
def wrong : Guesses := fun _ => ⟨0,true⟩
def dead : List Op := [gate 2 0 1 false]
def singleAnd : List Op := [gate 4 0 1 true]

/-- Two pins read the old register, then a rewrite kills the previous value.
Both budgets are attained at the same anchor. -/
theorem double_read :
    consumers outWire 2 [gate 2 2 2 true,gate 4 2 1 false] = 2 ∧
    U outWire overwrite wrong z = 1 ∧
    (inputs z).sum z z z z (prepared outWire overwrite (advice wrong) 1) = 2 ∧
    (roots z).sum z z z z (prepared outWire overwrite (advice wrong) 1) = 1 := by decide

theorem dead_root :
    U outWire dead wrong z = 0 ∧
    (roots z).sum z z z z (prepared outWire dead (advice wrong) 1) = 1 ∧
    (trim outWire dead).length = 0 := by decide

/-- For two unconstrained input bits, the product is neither zero nor a child. -/
theorem first_mark : J outWire singleAnd wrong 1 = 1 := by
  let a := Side.var 0
  let b := Side.var 1
  have n0 : ¬ ∀ x, (a.eval x && b.eval x) = false := by
    intro h
    have e := h (fun _ => true)
    exact Bool.noConfusion e
  have nl : ¬ ∀ x, (a.eval x && b.eval x) = a.eval x := by
    intro h
    have e := h (fun i => i == 0)
    exact Bool.noConfusion e
  have nr : ¬ ∀ x, (a.eval x && b.eval x) = b.eval x := by
    intro h
    have e := h (fun i => i == 1)
    exact Bool.noConfusion e
  have e : mass (flatPair true a b).1 ≠ 0 := by
    simp only [flatPair,if_true,if_neg n0,if_neg nl,if_neg nr]
    exact Nat.one_ne_zero
  let endLink : Link := ⟨fun x => step (gate 4 0 1 true) x 4,none⟩
  have p : prepared outWire singleAnd (advice wrong) 1 =
      [(single 0 (gate 4 0 1 true),endLink)] := by rfl
  rw [J,firsts,p]
  simp only [List.flatMap_cons,List.flatMap_nil,single,pairs,formal,List.append_nil]
  change (here (gate 4 0 1 true) (.flat a) (.flat b)).length = 1
  rw [here]
  split
  next h =>
    rw [joinV,flip_mass] at h
    exact False.elim (e h)
  next => rfl

/-- Uniformity on a coset by itself does not imply the first AND estimate.
One point is a coset, but never realizes both bits freely. -/
theorem missing_projection :
    Guards.Uniform [z] ∧ Live outWire singleAnd ∧
    Guards.pairSum [z] (L singleAnd) = 0 ∧ total [z] (U outWire singleAnd wrong) = 0 ∧
    J outWire singleAnd wrong 1 = 1 := by
  refine ⟨?_,⟨by decide,trivial⟩,rfl,rfl,first_mark⟩
  intro x hx y hy
  obtain rfl := List.mem_singleton.mp hx
  obtain rfl := List.mem_singleton.mp hy
  exact List.Perm.refl _
end Audit.Repair.Checks
