import MCSPAudit.IInnovation
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical
open X7 Spec.Test
theorem realizeRank (ids : Row) (nd : ids.Nodup) (o : Wire) (p : Prog) (r : Nat)
    {U : Domain} {tap : Tap} (tr : Tracks U tap p id [])
    (witness : ∀ d, Short ids r d → ∃ x, U x ∧ U (add x d) ∧ eval o p (add x d) ≠ eval o p x) :
    ∃ fs, Can (Heavy ids) (Base ids) (X p) fs ∧ (∀ f ∈ fs, Linear f) ∧
      fs.length = 2*O11.A p+width tap p+1 ∧ Far ids r fs := by
  let s : Nat → Signal := fun i => if i ∈ ids then raw i else blank
  obtain ⟨fs,h,l,e⟩ := compileScan tap ids nd o p (Base ids) (fun _ h => h) (fun _ h => base_linear h)
    s (by intro i; unfold s; split
          · exact .inr ⟨i,by assumption,rfl⟩
          · exact .inl rfl)
    [] (by simp)
  refine ⟨fs,h,l,?_,?_⟩
  · have q := congrArg List.length (e zero)
    simpa only [List.length_map,List.map_nil,List.nil_append,scan_size tap o p _] using q
  · intro d hd z
    have per : ∀ b ∈ scan tap o p d, b = false := by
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
    exact b (IR.silent tr o x _ hx hy (by simp) d rfl per)

theorem xor_traffic {ids : Row} {r F j : Nat} (o : Wire) (p : Prog)
    (nd : ids.Nodup)
    {U : Domain} {tap : Tap} (tr : Tracks U tap p id [])
    (witness : ∀ d, Short ids r d → ∃ x, U x ∧ U (add x d) ∧ eval o p (add x d) ≠ eval o p x)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < F^j) (pos : 1 ≤ F) :
    Bound ids.length (X p) (2*O11.A p+width tap p+1) r F := by
  obtain ⟨fs,h,l,e,far⟩ := realizeRank ids nd o p r tr witness
  rw [← e]
  exact xor_lemma nd h l far hr le big pos


theorem more_ports {n s i j r f : Nat} (a : Bound n s i r f) (e : i ≤ j) :
    Bound n s j r f := by
  unfold Bound at *
  refine Int.le_trans a ?_
  apply Int.mul_le_mul_of_nonneg_left _ (by omega)
  apply Int.add_le_add _ (Int.le_refl _)
  exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)

theorem xor_rank {ids : Row} {r F j W : Nat} {B : List Signal}
    (o : Wire) (p : Prog) {U : Domain} (a : AllRank U W B p id)
    (nd : ids.Nodup)
    (witness : ∀ d, Short ids r d → ∃ x, U x ∧ U (add x d) ∧ eval o p (add x d) ≠ eval o p x)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < F^j) (pos : 1 ≤ F) :
    Bound ids.length (X p) (2*O11.A p+W*countNew U p id []+1) r F ∧
    Bound ids.length (X p) (2*O11.A p+W*B.length+1) r F := by
  obtain ⟨tap,tr⟩ := tracking U p id []
  have e := xor_traffic o p nd tr witness hr le big pos
  have u := traffic a tr
  have v := Nat.mul_le_mul_left W (new_le_rank a)
  exact ⟨more_ports e (by omega),more_ports e (by omega)⟩

end Audit.IR
