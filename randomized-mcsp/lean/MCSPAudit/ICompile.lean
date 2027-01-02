import MCSPAudit.ISchedule
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

theorem compile {U : Domain} {l : Row} {v s : Env} {seen C : List Signal}
    {D : Nat} {p : Prog} (o : Wire) (a : State U l v s seen)
    (h : Schedule U D C p s seen) :
    ∃ (r : Wire) (t : Prog), S t = S p ∧ queries t ≤ debt U l v C ∧
      arity t ≤ D * queries t ∧ usesIn r t ⊆ l ∧
      ∀ x, U x → eval r t (v x) = eval o p (s x) := by
  induction p generalizing l v s seen with
  | nil =>
    obtain ⟨r,hr,eq⟩ := a.regs o.src
    refine ⟨remap r o,[],rfl,Nat.zero_le _,by simp [arity,queries],by simp [usesIn,remap,hr],?_⟩
    intro x hx
    simp [eval,remap,Wire.read,← eq x hx]
  | cons g p ih =>
    obtain ⟨b,hb⟩ := fresh l
    cases g with
    | bin g =>
      obtain ⟨j,hj,args,e⟩ := support_gate a.regs g b
      have fr : (Inst.bin j).dst ∉ l := by simp [Inst.dst,hj,hb]
      have st := emit a (.bin g) (.bin j) fr e
      obtain ⟨r,t,c,n,k,us,same⟩ := ih st h
      have ext := (extend (U := U) (v := v) (.bin j) fr).1
      refine ⟨r,.bin j::t,?_,Nat.le_trans n (debt_le ext _),k,prepend args us,same⟩
      simp [S,ordinary] at c ⊢
      exact c
    | ask q =>
      by_cases free : Have U l v (signal s (.ask q))
      · have st := update a (show Ext U l l v v from fun _ h => h) free
        obtain ⟨r,t,c,n,k,us,same⟩ := ih st h.2
        exact ⟨r,t,c,n,k,us,same⟩
      · obtain ⟨cl,nar⟩ := h.1.resolve_left (fun old => free (recall a old))
        obtain ⟨j,hj,args,len,e⟩ := support_query a.regs nar b
        have fr : (Inst.ask j).dst ∉ l := by simp [Inst.dst,hj,hb]
        have st := emit a (.ask q) (.ask j) fr e
        have ext := (extend (U := U) (v := v) (.ask j) fr).1
        have lt := decrease ext (.inr cl) free (st.saved _ List.mem_cons_self)
        obtain ⟨r,t,c,n,k,us,same⟩ := ih st h.2
        refine ⟨r,.ask j::t,c,?_,?_,prepend args us,same⟩
        · exact Nat.lt_of_le_of_lt n lt
        · rw [arity,queries,Nat.mul_succ]; omega

end Audit.IR
