import MCSPAudit.SAConstruct
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

def literalAt (t : Bits) (i : Nat) : Side := if t i then .var i else .neg (.var i)
def matchOn (l : Row) (t : Bits) (x : Bits) := l.all (fun i => x i == t i)
def Exact (Ω : List Bits) (ids : Row) (w : Nat) :=
  ∀ l : Row, l ⊆ ids → l.Nodup → l.length ≤ w → ∀ t,
    2^l.length * Ω.countP (matchOn l t) = Ω.length

theorem literal_eval (t : Bits) (i : Nat) (x : Bits) :
    (literalAt t i).eval x = (x i == t i) := by
  cases a : t i <;> cases b : x i <;> simp [literalAt,a,Side.eval,Side.row,Side.bias,parity,b]

theorem exact_patterns (hu : Uniform Ω) (pr : Spec.projects Ω ids r) : Exact Ω ids r := by
  intro l sub nd small t
  have h : Independent Ω (l.map (literalAt t)) := by
    induction l with
    | nil => trivial
    | cons i l ih =>
      obtain ⟨hi,s⟩ := List.cons_subset.mp sub
      obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
      obtain ⟨x,hx,e⟩ := pr _ sub small zero
      obtain ⟨y,hy,f⟩ := pr _ sub small (unitMask i)
      refine ⟨⟨x,hx,y,hy,?_,?_⟩,ih s d (by simp at small; omega)⟩
      · intro a ha
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
        have m : j ∈ i::l := List.mem_cons_of_mem i hj
        have q : i ≠ j := fun a => ne (a ▸ hj)
        rw [literal_eval,literal_eval,← e _ m,← f _ m]
        simp [zero,unitMask,beq_eq_false_iff_ne.mpr q]
      · rw [literal_eval,literal_eval,← e i List.mem_cons_self,← f i List.mem_cons_self]
        cases t i <;> simp [zero,unitMask]
  have eq : pass (l.map (literalAt t)) = matchOn l t := by
    funext x; simp [pass,List.all_map,Function.comp_def,literal_eval,matchOn]
  simpa only [eq,List.length_map] using exact_mass hu h

theorem valid {inputs s x} (p : mcsp ids inputs s x = true) : supported ids x := by
  obtain ⟨_,_,y,_,rfl⟩ := of_decide_eq_true p
  intro i h; simp [clamp,one] at h; exact h.1

theorem add_valid {x y} (a : supported ids x) (b : supported ids y) :
    supported ids (add x y) := by
  intro i h
  apply byContradiction
  intro n
  simp [add,Bool.eq_false_iff.mpr (fun t => n (a i t)),
    Bool.eq_false_iff.mpr (fun t => n (b i t))] at h

theorem trim {tests : List Bits} {s inputs}
    (c : Checks A tests (mcsp ids inputs s) ids P R r) :
    ∃ l, Checks A l (mcsp ids inputs s) ids P R r ∧
      l.length ≤ tests.length ∧ ∀ x ∈ l, supported ids x := by
  let l := tests.filter (fun x => decide (supported ids x))
  have mem (x) : x ∈ l ↔ x ∈ tests ∧ supported ids x := by simp [l]
  refine ⟨l,⟨?_,?_,?_⟩,List.length_filter_le _ _,fun x h => ((mem x).mp h).2⟩
  · intro x hx
    have t := c.yes x hx
    exact ⟨(mem _).mpr ⟨t.1,valid t.2⟩,t.2⟩
  · intro x hx y d p fix out
    have t := c.nearby x hx y d p fix out
    exact ⟨(mem _).mpr ⟨t.1,fun i e => byContradiction (fun n =>
      n (valid (c.yes x hx).2 i ((fix i n).trans e)))⟩,t.2⟩
  · intro v hv
    obtain ⟨x,hx,hy,e⟩ := c.change v hv
    have h : supported ids x := by
      cases q : mcsp ids inputs s x
      · have a : mcsp ids inputs s (add x v) = true := by
          rw [q] at e; cases w : mcsp ids inputs s (add x v) <;> simp_all
        have b := add_valid (valid a) hv.1
        rwa [show add (add x v) v = x by funext i; simp [add]] at b
      · exact valid q
    exact ⟨x,(mem _).mpr ⟨hx,h⟩,(mem _).mpr ⟨hy,add_valid h hv.1⟩,e⟩

end Audit.Sampling
