import MCSPAudit.ZExample
namespace Audit.Anchor
open Program Cut Packing Repair O11 IR X7 Comp Classical
noncomputable section

/-- Find a positive example determined among positives by a short coordinate list. -/
theorem teach {b : Nat} {L : List Bits} (ne : L ≠ []) (small : L.length < 2^(b+1)) :
    ∃ x ∈ L, ∃ P : Row, P.length ≤ b ∧
      ∀ y ∈ L, (∀ i ∈ P, x i = y i) → x = y := by
  induction b generalizing L with
  | zero =>
    match L with
    | [] => contradiction
    | [x] => exact ⟨x,by simp,[],by simp,by simp⟩
    | x::y::l => simp at small; omega
  | succ b ih =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil L ne
    by_cases same : ∀ y ∈ L, x = y
    · exact ⟨x,hx,[],by simp,fun y hy _ => same y hy⟩
    obtain ⟨y,diff⟩ := not_forall.mp same
    have d := not_imp.mp diff
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, x i = y i from fun f => d.2 (funext f))
    let p := fun z : Bits => z i == x i
    have len := (List.filter_append_perm p L).length_eq
    rw [List.length_append] at len
    rw [Nat.pow_succ] at small
    have cut : ∃ c : Bool, (L.filter (fun z => p z == c)) ≠ [] ∧
        (L.filter (fun z => p z == c)).length < 2^(b+1) := by
      by_cases u : (L.filter p).length < 2^(b+1)
      · exact ⟨true,List.ne_nil_of_mem (show x ∈ _ from List.mem_filter.mpr ⟨hx,by simp [p]⟩),by simpa using u⟩
      · have t : (L.filter (fun z => !(p z))).length < 2^(b+1) := by omega
        exact ⟨false,List.ne_nil_of_mem (show y ∈ _ from List.mem_filter.mpr ⟨d.1,by simp [p,Ne.symm hi]⟩),by simpa using t⟩
    obtain ⟨c,hc,lc⟩ := cut
    obtain ⟨u,hu,P,l,w⟩ := ih hc lc
    obtain ⟨um,uc⟩ := List.mem_filter.mp hu
    refine ⟨u,um,i::P,by simp [l],?_⟩
    intro z hz agree
    have eq : p z = p u := by simp [p,agree i (by simp)]
    exact w z (List.mem_filter.mpr ⟨hz,by rwa [eq]⟩) (fun j hj => agree j (by simp [hj]))

end
end Audit.Anchor
