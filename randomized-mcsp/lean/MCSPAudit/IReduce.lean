import MCSPAudit.ICompile
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

structure Reduction (U : Domain) (ids : Row) (c r : Coin) (D m : Nat) : Prop where
  size : S r.2 = S c.2
  calls : queries r.2 ≤ m+1
  ports : arity r.2 ≤ D*m+1
  over : O11.excess r.2 ≤ (D-1)*m
  legal : usesIn r.1 r.2 ⊆ ids
  same : ∀ x, U x → runCoin r x = runCoin c x

theorem reduce {U : Domain} {D : Nat} {ids : Row} {C : List Signal}
    (ne : ids ≠ []) (dom : ∀ x, U x → supported ids x)
    (c : Coin) (h : Schedule U D C c.2 id []) :
    ∃ r, Reduction U ids c r D C.length := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil ids ne
  obtain ⟨b,hb⟩ := fresh ids
  let q : Query := ⟨b,[i],by simp,fun _ => false⟩
  let v := advance id (.ask q)
  have z : Have U (b::ids) v (fun _ => false) :=
    ⟨⟨b,false⟩,List.mem_cons_self,fun _ _ => by simp [v,advance,tick,write,Inst.dst,q,val,Wire.read]⟩
  have init : State U (b::ids) v id [] := by
    refine ⟨?_,by simp,z⟩
    intro j
    by_cases hj : j ∈ ids
    · have e : j ≠ b := fun e => hb (e ▸ hj)
      exact ⟨⟨j,false⟩,List.mem_cons_of_mem _ hj,fun _ _ => by
        simp [v,advance,tick,write,Inst.dst,q,Wire.read,e]⟩
    · apply z.flip
      exact ⟨false,fun x hx => Bool.eq_false_iff.mpr (fun a => hj (dom x hx j a))⟩
  obtain ⟨o,p,cost,n,k,us,eq⟩ := IR.compile c.1 init h
  have le := Nat.le_trans n (show debt U (b::ids) v C ≤ C.length from List.countP_le_length)
  refine ⟨(o,.ask q::p),cost,Nat.succ_le_succ le,?_,?_,prepend (g := .ask q)
    (by simp [Inst.args,q,hi]) us,eq⟩
  have u := Nat.le_trans k (Nat.mul_le_mul_left D le)
  · simp only [arity,q,List.length_cons,List.length_nil]; omega
  · have bal := (split_cost p).2.1
    have t := Nat.mul_le_mul_right (queries p) (show D ≤ D-1+1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at t
    have := Nat.mul_le_mul_left (D-1) le
    simp only [O11.excess,q,List.length_cons,List.length_nil]
    omega

theorem clean_uses (o : Wire) (p : Prog) : usesIn o (O11.clean o p) ⊆ usesIn o p := by
  induction p with
  | nil => exact fun _ e => e
  | cons g p ih =>
    rw [O11.clean,usesIn]
    split
    · intro i hi
      rcases List.mem_append.mp hi with e|e
      · exact List.mem_append_left _ e
      · obtain ⟨m,n⟩ := List.mem_filter.mp e
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨ih m,n⟩)
    next h =>
      intro i hi
      have ne : i ≠ g.dst := fun e => h (List.count_pos_iff.mpr (e ▸ hi))
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨ih hi,by simp [ne]⟩)

end Audit.IR
