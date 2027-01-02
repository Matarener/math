import MCSPAudit.IMain
import MCSPAudit.IXor
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

open Sampling (mcsp Plan)
variable {ids : Row} {inputs : List Bits} {s : Nat}
noncomputable def huge (ne : ids ≠ []) (inputs : List Bits) (s : Nat) : Query :=
  ⟨0,ids,by obtain ⟨i,h⟩ := List.exists_mem_of_ne_nil ids ne; exact List.length_pos_of_mem h,fun z => decide
    (∃ x, supported ids x ∧ ids.map x = z ∧ mcsp ids inputs s x = true)⟩

theorem one_call (ne : ids ≠ []) (inputs : List Bits) (s : Nat) :
    let p := [Inst.ask (huge ne inputs s)]
    S p = 0 ∧ queries p = 1 ∧ arity p = ids.length ∧
    AllRank (supported ids) ids.length [mcsp ids inputs s] p id ∧
    ∀ x, supported ids x → eval ⟨0,false⟩ p x = mcsp ids inputs s x := by
  have e (x) (hx : supported ids x) :
      signal id (.ask (huge ne inputs s)) x = mcsp ids inputs s x := by
    apply Bool.eq_iff_iff.mpr
    unfold signal val huge
    simp only [id_eq,decide_eq_true_eq]
    constructor
    · rintro ⟨y,hy,eq,m⟩
      have xy : y = x := by
        funext i
        by_cases h : i ∈ ids
        · exact List.map_inj_left.mp eq i h
        · rw [Bool.eq_false_iff.mpr (fun a => h (hy i a)),Bool.eq_false_iff.mpr (fun a => h (hx i a))]
      exact xy ▸ m
    · exact fun h => ⟨x,hx,rfl,h⟩
  refine ⟨rfl,rfl,rfl,⟨⟨⟨_,List.Sublist.refl _,false,?_⟩,Nat.le_refl _⟩,trivial⟩,?_⟩
  · intro x hx
    simp [parityOf,combine,e x hx]
  · intro x hx
    simpa [eval,Wire.read,tick,Inst.dst,write,signal,huge,val] using e x hx

theorem all_pins {tests Y : List Bits} {R r b W : Nat}
    (pl : Plan ids inputs s R r b Y tests) (nd : ids.Nodup) (hr : 2 ≤ r)
    (nar : Narrow (fun x => x ∈ tests) W id (mcsp ids inputs s)) :
    ids.length ≤ W := by
  obtain ⟨l,_,le,reads⟩ := nar
  apply Nat.le_trans _ le
  apply Col.incl nd
  intro i hi
  obtain ⟨x,hx,hy,ne⟩ := pl.checks.change _ (X7.single_short nd hi hr)
  apply byContradiction
  intro bad
  apply ne
  apply reads _ _ hy hx
  intro j hj
  have diff : i ≠ j := fun e => bad (e ▸ hj)
  simp [add,unitMask,beq_eq_false_iff_ne.mpr diff]

end Audit.IR
