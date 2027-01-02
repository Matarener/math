import MCSPAudit.YSound
namespace Audit.Anchor
open Program Cut Packing Repair O11 IR X7 Comp Classical
noncomputable section

open Spec.Test
structure Ready (ids : Row) (z : State) (pool : Signal → Prop) : Prop where
  base : ∀ f, Base ids f → pool f
  valid : ∀ f, pool f → Valid ids f
  regs : ∀ i, pool (z.f i)
  ports : ∀ f ∈ z.rows, pool f

variable {ids : Row} {pool : Signal → Prop} {z : State}
theorem extend (nd : ids.Nodup) (rd : Ready ids z pool)
    {a b : Signal} (ha : pool a) (hb : pool b) (k l r : Bool) :
    let c := result z.rows k l r a b
    ∃ next : Signal → Prop, (∀ f, pool f → next f) ∧ next c ∧
      (∀ f, next f → Valid ids f) ∧
      ∀ n fs, Can (Heavy ids) next n fs →
        Can (Heavy ids) pool (charge k z.rows a b + n) fs := by
  dsimp only
  by_cases h : k = false ∧ OpenPair z.rows a b
  · have e : result z.rows k l r a b = X7.plus a b := by
      simp [result,h.1,h.2.1,h.2.2.1,h.2.2.2]
    rw [e,charge,if_pos h]
    let c := X7.plus a b
    have va := extend_valid (rd.valid _ ha) (rd.valid _ hb)
    by_cases u : Base ids c
    · refine ⟨pool,fun _ v => v,rd.base c u,rd.valid,?_⟩
      intro n fs can
      rw [Nat.add_comm]; exact .skip can
    have heavy : Heavy ids c := by
      have eq : (fun x => c (restrictTo ids x)) = c := funext va.2
      rcases classification ids nd c va.1 with ⟨_,m⟩|⟨_,i,hi,m⟩|⟨m,_⟩
      · exact False.elim (u (.inl (eq.symm.trans m)))
      · exact False.elim (u (.inr ⟨i,hi,eq.symm.trans m⟩))
      · exact m
    refine ⟨fun f => pool f ∨ f = c, fun _ v => .inl v, .inr rfl, ?_, ?_⟩
    · exact fun f v => v.elim (rd.valid f) (fun e => e.symm ▸ va)
    · intro n fs can
      rw [Nat.add_comm]; exact .gate ha hb heavy can
  · rw [charge,if_neg h]
    refine ⟨pool,fun _ v => v,?_,rd.valid,fun _ _ g => by simpa using g⟩
    rcases aliases (l := l) (r := r) h with e|e|e
    · exact rd.base _ (.inl e)
    · rwa [e]
    · rwa [e]

theorem compile (nd : ids.Nodup) (rd : Ready ids z pool)
    (o : Wire) (t : Tap) (p : Prog) (x : Bits) :
    let w := walk t p x z
    ∃ n, w.C = z.C + n ∧ Can (Heavy ids) pool n (finish o w) ∧
      ∀ f ∈ finish o w, Linear f := by
  induction p generalizing pool z x with
  | nil =>
    have h : ∀ f ∈ finish o z, pool f := by
      intro f hf
      rcases List.mem_append.mp hf with u|u
      · exact rd.ports _ u
      · simp at u; rw [u]; exact rd.regs _
    exact ⟨0,rfl,.done h,fun f hf => (rd.valid f (h _ hf)).1⟩
  | cons g p ih =>
    rw [walk]
    cases g with
    | ask q =>
      apply ih (pool := pool)
      refine ⟨rd.base,rd.valid,?_,?_⟩
      · intro i
        simp only [move,put]
        split
        · exact rd.base _ (.inl rfl)
        · exact rd.regs _
      · intro f hf
        rcases List.mem_append.mp hf with u|u
        · exact rd.ports _ u
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
        exact rd.regs _
    | bin g =>
      obtain ⟨next,subp,v,valid,can⟩ := extend nd rd (rd.regs g.left.src) (rd.regs g.right.src)
        g.isAnd (g.left.read x) (g.right.read x)
      have data : Ready ids (move t p x z (.bin g)) next := by
        refine ⟨fun f h => subp _ (rd.base f h),valid,?_,?_⟩
        · intro i
          simp only [move,put]
          split
          · exact v
          · exact subp _ (rd.regs _)
        · intro f hf
          rcases List.mem_append.mp hf with u|u
          · exact subp _ (rd.ports _ u)
          unfold test at u
          split at u
          · simp at u; rw [u]; exact subp _ (rd.regs _)
          · contradiction
      obtain ⟨n,e,q,l⟩ := ih data (tick (.bin g) x)
      exact ⟨_,e.trans (Nat.add_assoc _ _ _),can n _ q,l⟩

end
end Audit.Anchor
