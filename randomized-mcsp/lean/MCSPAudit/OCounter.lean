import MCSPAudit.ONand
import MCSPAudit.OGain
namespace Audit.O11
open Program Cut Packing Repair

open Sampling (matchOn mcsp all_positive)
open X7 (supported)
variable {ids : Row}

theorem constants (ne : ids ≠ []) : Easy ids (fun _ => false) ∧ Easy ids (fun _ => true) := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil ids ne
  have f : Easy ids (fun _ => false) := by simpa using (raw_wire hi).conj (raw_wire hi).inv
  exact ⟨f,by simpa using f.inv⟩

theorem match_easy (ne : ids ≠ []) (y : Bits) (l : Row) (sub : l ⊆ ids) :
    Easy ids (matchOn l y) := by
  induction l with
  | nil => exact (constants ne).2
  | cons i l ih =>
    obtain ⟨hi,h⟩ := List.cons_subset.mp sub
    have a : Easy ids (fun x => x i == y i) := by
      cases e : y i
      · simpa using (raw_wire hi).inv
      · simpa using raw_wire hi
    exact a.conj (ih h)

theorem dnf (ne : ids ≠ []) (ys : List Bits) :
    Easy ids (fun x => ys.any (fun y => matchOn ids y x)) := by
  induction ys with
  | nil => exact (constants ne).1
  | cons y ys ih => exact (match_easy ne y ids (fun _ e => e)).disj ih

theorem extent (l : Row) : ∃ b, ∀ i ∈ l, i < b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons i l ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b+i+1,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · omega
    · have := h _ hj; omega

theorem match_iff {x y : Bits} (hx : supported ids x) (hy : supported ids y) :
    matchOn ids y x = true ↔ x = y := by
  simp only [matchOn,List.all_eq_true,beq_iff_eq]
  constructor
  · intro a
    funext i
    by_cases h : i ∈ ids
    · exact a i h
    · rw [Bool.eq_false_iff.mpr (fun u => h (hx i u)),
          Bool.eq_false_iff.mpr (fun u => h (hy i u))]
  · intro e; rw [e]; simp

/-- Unlimited repeated calls to ONE fixed two-input oracle decide MCSP
exactly with zero ordinary gates. There is no efficiency claim for the DNF. -/
theorem free_mcsp (nd : ids.Nodup) (ne : ids ≠ []) (inputs : List Bits) (s : Nat) :
    ∃ (o : Wire) (p : Prog), onlyNand p ∧ S p = 0 ∧ arity p = 2*queries p ∧
      ∀ x, supported ids x → eval o p x = mcsp ids inputs s x := by
  obtain ⟨ys,_,a⟩ := all_positive nd inputs s
  obtain ⟨b,hb⟩ := extent ids
  obtain ⟨p,i,hp,_,eq⟩ := (dnf ne ys).free b hb
  refine ⟨⟨i,false⟩,p,hp,(nand_cost hp).1,(nand_cost hp).2.1,?_⟩
  intro x hx
  rw [execute_eval,Wire.read]
  simp only [Bool.xor_false,eq]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,← a]
  constructor
  · rintro ⟨y,hy,h⟩
    rw [(match_iff hx (Sampling.valid ((a y).mp hy))).mp h]
    exact hy
  · exact fun h => ⟨x,h,(match_iff hx hx).mpr rfl⟩

end Audit.O11
