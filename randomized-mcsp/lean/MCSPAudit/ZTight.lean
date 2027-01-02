import MCSPAudit.ZThin
import MCSPAudit.ZRankMin
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical
open X7 Spec.Test
theorem realizeT (ids : Row) (nd : ids.Nodup) (o : Wire) (p : Prog) (r : Nat)
    {U : Domain} {tap : Tap} (tr : Tracks U tap p id [])
    (witness : ∀ d, Short ids r d → ∃ x, U x ∧ U (add x d) ∧ eval o p (add x d) ≠ eval o p x) :
    ∃ fs, Can (Heavy ids) (Base ids) (keepX p zero) fs ∧ (∀ f ∈ fs, Linear f) ∧
      fs.length = portsKept tap o p zero ∧ Far ids r fs := by
  let s : Nat → Signal := fun i => if i ∈ ids then raw i else blank
  obtain ⟨fs,h,l,e⟩ := compileThin tap ids nd o p (Base ids) (fun _ h => h) (fun _ h => base_linear h)
    s (by intro i; unfold s; split
          · exact .inr ⟨i,by assumption,rfl⟩
          · exact .inl rfl)
    zero (by simp [Marked,zero]) [] (by simp)
  refine ⟨fs,h,l,?_,?_⟩
  · have q := congrArg List.length (e zero)
    simpa only [List.length_map,List.map_nil,List.nil_append,compact_len tap o p zero _] using q
  · intro d hd z
    have per : ∀ b ∈ compact tap o p zero d, b = false := by
      have u : (fun i => s i d) = d := by
        funext i
        unfold s
        split
        · rfl
        next hi => exact (Bool.eq_false_iff.mpr (fun v => hi (hd.1 i v))).symm
      have a := e d
      rw [u,List.map_nil,List.nil_append] at a
      intro b hb
      rw [← a] at hb
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
      exact z f hf
    obtain ⟨x,hx,hy,b⟩ := witness d hd
    exact b (IR.silent tr o x _ hx hy (by simp) d rfl (recover_scan tap o p (by simp [Masked,zero]) per))

theorem xor_tight {ids : Row} {r F j : Nat} (o : Wire) (p : Prog)
    (nd : ids.Nodup)
    {U : Domain} {tap : Tap} (tr : Tracks U tap p id [])
    (witness : ∀ d, Short ids r d → ∃ x, U x ∧ U (add x d) ∧ eval o p (add x d) ≠ eval o p x)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < F^j) (pos : 1 ≤ F) :
    Bound ids.length (keepX p zero) (portsKept tap o p zero) r F := by
  obtain ⟨fs,h,l,e,far⟩ := realizeT ids nd o p r tr witness
  rw [← e]
  exact xor_lemma nd h l far hr le big pos



theorem price (tap : Tap) (o : Wire) (w : Guesses) (p : Prog) :
    let old := 4*X p + 9*(2*O11.A p + width tap p + 1)
    let new := 4*keepX p zero + 9*portsKept tap o p zero
    let m := fixedLeaves tap o w p 0 0 id
    new + 2*m ≤ old ∧
    (twiceX p zero = 0 → new + 4*m ≤ old) ∧
    new + 9*m = old + 5*saveX p zero + 9*twiceX p zero := by
  have v := balance tap o p zero
  have q := exact_ports tap o p zero
  have le : twiceX p zero ≤ saveX p zero := by
    suffices ∀ r k, twiceX r k ≤ saveX r k from this p zero
    intro r
    induction r with
    | nil => exact fun _ => Nat.le_refl _
    | cons g r ih =>
      intro k
      have h := ih (updateK k g)
      cases g with
      | ask => exact h
      | bin g =>
        unfold saveX twiceX at *
        rw [chargeG,chargeG]
        apply Nat.add_le_add _ h
        unfold both flagged
        cases g.isAnd <;> cases k g.left.src <;> cases k g.right.src <;> decide
  dsimp only
  rw [billed]
  omega

end Audit.Comp
