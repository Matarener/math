import MCSPAudit.AboveTwo
namespace Audit.X7
open Packing
open Spec.Test (Linear)

/-- The unrestricted model starts with zero and the input coordinates.
At any step it may reuse any earlier value on either pin and keep it
available. Outputs may contain repetitions, inputs and zeros. -/
abbrev Circuit (ids : Row) (s : Nat) (fs : Forms) :=
  Can (fun _ => True) (Base ids) s fs

theorem normalize {ids : Row} (nd : ids.Nodup) {pool : Signal → Prop} {s fs}
    (base : ∀ f, Base ids f → pool f) (ok : ∀ f, pool f → Valid ids f)
    (c : Can (fun _ => True) pool s fs) :
    Can (Heavy ids) pool s fs ∧ ∀ f ∈ fs, Linear f := by
  induction c with
  | done mem => exact ⟨.done mem,fun f hf => (ok f (mem f hf)).1⟩
  | skip _ ih =>
    have h := ih base ok
    exact ⟨.skip h.1,h.2⟩
  | @gate pool a b s fs ha hb _ _ ih =>
    have v := extend_valid (ok a ha) (ok b hb)
    obtain ⟨t,h⟩ := ih (fun f e => .inl (base f e))
      (fun f e => e.elim (ok f) (fun q => q.symm ▸ v))
    refine ⟨?_,h⟩
    by_cases u : Base ids (plus a b)
    · have eq : (fun f => pool f ∨ f = plus a b) = pool := by
        funext f; apply propext
        exact ⟨fun e => e.elim id (fun z => z.symm ▸ base _ u),Or.inl⟩
      rw [eq] at t
      exact .skip t
    refine .gate ha hb ?_ t
    have eq := funext v.2
    rcases classification ids nd _ v.1 with ⟨_,z⟩|⟨_,i,hi,z⟩|⟨m,_⟩
    · exact False.elim (u (.inl (eq.symm.trans z)))
    · exact False.elim (u (.inr ⟨i,hi,eq.symm.trans z⟩))
    · exact m

theorem arbitrary_xor {ids : Row} {fs : Forms} {s r F j : Nat}
    (nd : ids.Nodup) (c : Circuit ids s fs) (far : Far ids r fs)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < F^j) (pos : 1 ≤ F) :
    Bound ids.length s fs.length r F := by
  obtain ⟨a,b⟩ := normalize nd (fun _ h => h) (fun _ h => base_linear h) c
  exact xor_lemma nd a b far hr le big pos

/-- An integer witness for F. Minimality makes it at most one plus
the real j-th root. -/
theorem choose_factor (N j : Nat) (p : 1 ≤ j) :
    ∃ F : Nat, 1 ≤ F ∧ N < F^j ∧ (F-1)^j ≤ N := by
  have top : ∃ F : Nat, N < F^j := by
    refine ⟨N+1,?_⟩
    have h := Nat.pow_le_pow_right (n := N+1) (by omega) p
    rw [Nat.pow_one] at h; omega
  obtain ⟨F,h,k⟩ := Guards.minimum top
  have pos : 1 ≤ F := by
    by_cases a : F=0
    · rw [a,Nat.zero_pow (by omega)] at h; omega
    · omega
  exact ⟨F,pos,h,Nat.le_of_not_gt (fun e => by have := k _ e; omega)⟩
end Audit.X7
