import MCSPAudit.FieldRun
namespace Audit.C8.F512
open Inner

noncomputable def quick (p : Op) : Wide → Wide :=
  Prod.rec (fun a b v i =>
    if i.val == b.val then
      if a.val == b.val then v i else v i ^^^ v a
    else v i) p

noncomputable def fold (l : List Op) : Wide → Wide :=
  List.rec (motive := fun _ => Wide → Wide) (fun x => x)
    (fun p _ f x => f (quick p x)) l

theorem fold_eq (l : List Op) (x : Wide) : fold l x = runN l x := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
    have e : quick p x = stepN p x := by
      obtain ⟨a,b⟩ := p
      funext i
      simp only [quick,stepN,beq_iff_eq,← Fin.ext_iff]
      split <;> split <;> simp_all
    change fold l (quick p x) = _
    rw [ih,e,runN]
end Audit.C8.F512
