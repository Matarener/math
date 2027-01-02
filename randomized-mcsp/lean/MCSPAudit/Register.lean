import MCSPAudit.Static
/-! Carry the original instruction number on every permanent AND slot.
Identical histories at two gates must still have different owners. -/
namespace Audit.Cut
open Guards Program
abbrev Book := List (Nat × List Frame)

noncomputable def register : Raw → Tests → Book
  | .reg _, _ | .stop _, _ => []
  | .node i g l r, h =>
    (own g.isAnd h).map (fun f => (i,f)) ++
    register l (down g.isAnd (signed (fixedSide r) g.right.sign) h) ++
    register r (down g.isAnd (signed (fixedSide l) g.left.sign) h)

noncomputable def book (ts : Grove) : Book := ts.flatMap (fun p => register p.1 [])

theorem register_spec (t : Raw) (h : Tests) :
    (register t h).map Prod.snd = slots t h ∧
    (register t h).map Prod.fst = (t.tags.filter Prod.snd).map Prod.fst := by
  induction t generalizing h with
  | reg | stop => exact ⟨rfl,rfl⟩
  | node i g l r il ir =>
    simp only [register,slots,Raw.tags,List.map_append,(il _).1,(ir _).1,
      (il _).2,(ir _).2,List.filter_cons,List.filter_append]
    cases e : g.isAnd <;> simp [own,tag,e]

theorem book_spec (ts : Grove) :
    (book ts).map Prod.snd = pool ts ∧
    (book ts).map Prod.fst = ((inventory ts).filter Prod.snd).map Prod.fst := by
  induction ts with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    change ((register t.1 [] ++ book ts).map Prod.snd = slots t.1 [] ++ pool ts) ∧
      (register t.1 [] ++ book ts).map Prod.fst =
        ((t.1.tags ++ inventory ts).filter Prod.snd).map Prod.fst
    simp only [List.map_append,List.filter_append,ih.1,ih.2,
      (register_spec t.1 []).1,(register_spec t.1 []).2,and_self]

theorem relabel {α β : Type} (f : α → β) (xs : List β) (ys : List α)
    (p : xs.Perm (ys.map f)) :
    ∃ zs, List.Perm zs ys ∧ zs.map f = xs := by
  induction xs generalizing ys with
  | nil =>
    have he := p.length_eq
    simp at he
    have eq := List.length_eq_zero_iff.mp he.symm
    subst ys
    exact ⟨[],.nil,rfl⟩
  | cons a xs ih =>
    have ha := p.mem_iff.mp List.mem_cons_self
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hb
    have pm : (u ++ b :: v).Perm (b :: (u ++ v)) := List.perm_middle
    have pp : (f b :: xs).Perm (f b :: (u ++ v).map f) := p.trans (pm.map f)
    obtain ⟨zs,q,e⟩ := ih _ pp.cons_inv
    exact ⟨b :: zs, (q.cons b).trans pm.symm,by rw [List.map_cons,e]⟩

theorem prepared_perm (o : Wire) (p : List Op) (adv : Advice) {B : Nat} (pos : 0 < B) :
    (inventory (prepared o p adv B)).Perm (source p 0) :=
  (split_spec pos (initial o p adv)).perm.trans (partition o adv p 0 id)

theorem slot_count (o : Wire) (p : List Op) (adv : Advice) {B : Nat} (pos : 0 < B) :
    (pool (prepared o p adv B)).length = ands p := by
  let ts := prepared o p adv B
  have h := book_spec ts
  have hp := prepared_perm o p adv pos
  rw [← h.1,List.length_map,← List.length_map (f := Prod.fst),h.2,List.length_map,
    ← List.countP_eq_length_filter]
  exact (hp.countP_eq _).trans (source_cost p 0).2

/-- Stronger than a numerical bound on the number of bills. A permutation
of the same static, numbered book supports ALL receipts together. -/
theorem distinct_charges (o : Wire) (p : List Op) (adv : Advice) {B : Nat} (pos : 0 < B)
    (x : Bits) :
    ∃ bs : Book, bs.Perm (book (prepared o p adv B)) ∧
      (bs.map Prod.fst).Nodup ∧
      (bs.map Prod.fst).Perm (((source p 0).filter Prod.snd).map Prod.fst) ∧
      Fits x (receipts x (reduced o p adv B x)) (bs.map Prod.snd) := by
  let ts := prepared o p adv B
  obtain ⟨ls,perm,fit⟩ := route x ts
  rw [← (book_spec ts).1] at perm
  obtain ⟨bs,q,e⟩ := relabel Prod.snd _ _ perm
  have pp := q.map Prod.fst
  rw [(book_spec ts).2] at pp
  have pn := pp.trans (((prepared_perm o p adv pos).filter Prod.snd).map Prod.fst)
  refine ⟨bs,q,pn.nodup_iff.mpr ?_,pn,?_⟩
  · apply (List.filter_sublist.map Prod.fst).nodup
    rw [numbers]
    exact List.nodup_range' 1
  · rw [reduced,same_bills,e]
    exact fit

theorem reduced_route (o : Wire) (p : List Op) (adv : Advice) {B : Nat} (pos : 0 < B)
    (x : Bits) : Cover x (receipts x (reduced o p adv B x)) (pool (prepared o p adv B)) := by
  obtain ⟨bs,q,_,_,fit⟩ := distinct_charges o p adv pos x
  have perm := q.map Prod.snd
  rw [(book_spec _).1] at perm
  exact ⟨_,perm,fit⟩
end Audit.Cut
