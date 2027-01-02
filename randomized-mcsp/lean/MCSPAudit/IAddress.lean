import MCSPAudit.ILegal
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

variable {I : Row}
def ChOk (I : Row) (a : Chunk) := TreeOk I I a.root ∧ ForestOk I I a.more

theorem det_ok (B : Nat) {a : Chunk} (h : ChOk I a) :
    ChOk I (detach B a) := by
  unfold detach
  split
  · refine ⟨by simp [TreeOk,LinkOk],?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|e
    · exact ⟨h.1,by simp [LinkOk]⟩
    · exact h.2 _ e
  · exact h

theorem chop_ok (B : Nat) (t : Raw) (h : TreeOk I I t) :
    ChOk I (chop B t) := by
  induction t with
  | reg | stop => exact ⟨h,by simp [chop,ForestOk]⟩
  | node i g a b ia ib =>
    have u := det_ok B (ia h.1)
    have v := det_ok B (ib h.2)
    refine ⟨⟨u.1,v.1⟩,?_⟩
    intro z hz
    rcases List.mem_append.mp hz with e|e
    · exact u.2 _ e
    · exact v.2 _ e

theorem coords_ok (t : Raw) (a : TreeOk I I t) : coords t ⊆ I := by
  induction t with
  | reg j => simpa [coords] using (show j ∈ I from a)
  | stop b =>
    cases e : b.guess with
    | none => simp [coords,e]
    | some w => simp [coords,e,show w.src ∈ I from a w e]
  | node _ _ _ _ ih ig =>
    intro j hj
    exact (List.mem_append.mp hj).elim (fun m => ih a.1 m) (fun m => ig a.2 m)

theorem address_ok {o : Wire} {p : Prog} (h : usesIn o p ⊆ I)
    (B : Nat) (w : Guesses) (hw : ∀ i, (w i).src ∈ I) :
    (prepared11 o p w B).flatMap addresses ⊆ I := by
  intro j hj
  obtain ⟨t,ht,m⟩ := List.mem_flatMap.mp hj
  obtain ⟨a,ha,u⟩ := List.mem_flatMap.mp ht
  obtain ⟨r,s⟩ := forest_ok o w hw p h 0 0 id a ha
  have c := chop_ok B a.1 r
  have good : TreeOk I I t.1 ∧ LinkOk I t.2 := by
    rcases List.mem_cons.mp u with rfl|e
    · exact ⟨c.1,s⟩
    · exact c.2 t e
  unfold addresses at m
  rcases List.mem_append.mp m with d|d
  · exact coords_ok _ good.1 d
  · cases e : t.2.guess with
    | none => simp [e] at d
    | some z => simp [e] at d; exact d ▸ good.2 z e

end Audit.IR
