import MCSPAudit.YTeach
namespace Audit.Anchor
open Program Cut Packing Repair O11 IR X7 Comp Classical
noncomputable section

open Sampling (mcsp volume countBound)
def Alone (ids : Row) (inputs : List Bits) (s : Nat) (x : Bits) (P : Row) :=
  mcsp ids inputs s x = true ∧
    ∀ y, mcsp ids inputs s y = true → (∀ i ∈ P, x i = y i) → x = y

theorem pick {ids : Row} {inputs : List Bits} {s b : Nat} (nd : ids.Nodup)
    (small : countBound inputs.length s < 2^(b+1)) :
    ∃ x P, Alone ids inputs s x P ∧ P.length ≤ b := by
  obtain ⟨L,n,h⟩ := Sampling.all_positive nd inputs s
  have v := Sampling.count_mcsp (ids := ids) (inputs := inputs) (s := s) n (fun x => (h x).mp)
  obtain ⟨x,hx,P,l,eq⟩ := teach (List.ne_nil_of_mem ((h zero).mpr (Sampling.mcsp_zero _ _ _)))
    (Nat.lt_of_le_of_lt v small)
  exact ⟨x,P,⟨(h x).mp hx,fun y hy => eq y ((h y).mpr hy)⟩,l⟩

theorem neighborhood {ids P : Row} {inputs : List Bits} {s r : Nat} {x : Bits}
    (nd : ids.Nodup) (ne : ids ≠ []) (a : Alone ids inputs s x P) :
    ∃ tests : List Bits, tests.length ≤ volume ids.length r ∧
      (∀ y ∈ tests, supported ids y) ∧ x ∈ tests ∧
      ∀ d, Short ids r d → (∀ i ∈ P, d i = false) →
        add x d ∈ tests ∧ mcsp ids inputs s (add x d) ≠ mcsp ids inputs s x := by
  let tests := ((ball ids r).map (add x)).filter (fun y => decide (supported ids y))
  have hits (d : Bits) (hd : supported ids d) (len : weight ids d ≤ r) :
      add x d ∈ tests := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map_of_mem (covers nd hd len),decide_eq_true
      (Sampling.add_valid (Sampling.valid a.1) hd)⟩
  refine ⟨tests,Nat.le_trans (List.length_filter_le _ _) ?_,
    fun y h => of_decide_eq_true (List.mem_filter.mp h).2,?_,?_⟩
  · simpa only [ball,List.length_map] using string_size ids ne r
  · have u := hits zero (by simp [supported,zero]) (by
      have empty : ids.countP zero = 0 := List.countP_eq_zero.mpr (by simp [zero])
      exact Nat.le_trans (Nat.le_of_eq empty) (Nat.zero_le _))
    rwa [show add x zero = x by funext i; simp [add,zero]] at u
  · intro d hd q
    refine ⟨hits d hd.1 hd.2.2,?_⟩
    intro eq
    have f := a.2 _ (eq.trans a.1) (fun i hi => by simp [add,q i hi])
    obtain ⟨i,_,t⟩ := hd.2.1
    have e := congrFun f i
    cases u : x i <;> simp [add,u,t] at e

end
end Audit.Anchor
