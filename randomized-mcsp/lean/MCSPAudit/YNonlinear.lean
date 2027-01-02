import MCSPAudit.YBound
namespace Audit.Anchor
open Program Cut Packing Repair O11 IR X7 Comp Classical
noncomputable section

open Spec.Test
def Nonlinear (rows : Forms) (a b : Signal) (l r : Bool) :=
  ¬ ∃ f, Linear f ∧ ∀ d, Silent rows d → f d = delta true l r (a d) (b d)

theorem opposite {rows a b} (q : OpenPair rows a b) :
    ∃ d e, Silent rows d ∧ Silent rows e ∧ a d ≠ b d ∧
      ((a d = true → b e = true) ∧ (b d = true → a e = true)) := by
  obtain ⟨d,h⟩ := not_forall.mp q.2.2
  obtain ⟨m,dif⟩ := not_imp.mp h
  cases u : a d
  · obtain ⟨e,s,t⟩ := genuine q
    exact ⟨d,e,m,s,dif,by simp [u,t]⟩
  · obtain ⟨e,s,t⟩ := genuine (show OpenPair rows b a from
      ⟨q.2.1,q.1,fun he => q.2.2 (fun x h => (he x h).symm)⟩)
    have z : b d = false := Bool.eq_false_iff.mpr (fun h => dif (u.trans h.symm))
    exact ⟨d,e,m,s,dif,by simp [z,t]⟩

theorem curvature (l r a b c e : Bool) (dif : a ≠ b)
    (cross : (a = true → e = true) ∧ (b = true → c = true)) :
    (delta true l r a b ^^ delta true l r c e) ≠ delta true l r (a ^^ c) (b ^^ e) := by
  revert dif cross
  cases a <;> cases b <;> cases c <;> cases e <;> cases l <;> cases r <;> decide

theorem nonlinear_iff {rows a b} (out : ∀ f ∈ rows, Linear f)
    (la : Linear a) (lb : Linear b) (l r : Bool) :
    Nonlinear rows a b l r ↔ OpenPair rows a b := by
  constructor
  · intro non
    apply byContradiction
    intro h
    apply non
    refine ⟨result rows true l r a b,?_,?_⟩
    · rcases aliases (rows := rows) (a := a) (b := b) (k := true)
        (l := l) (r := r) (by simp) with e|e|e
      · rw [e]; exact fun _ _ => rfl
      · rwa [e]
      · rwa [e]
    · intro d hd
      apply local_rule true l r hd
      simp [Silent,test,h]
  · intro q
    rintro ⟨f,lf,eq⟩
    obtain ⟨d,e,hd,he,dif,cross⟩ := opposite q
    have m : Silent rows (add d e) := by
      intro w hw
      rw [out w hw,hd w hw,he w hw]; rfl
    have bad := eq _ m
    rw [lf,la,lb,eq d hd,eq e he] at bad
    exact curvature l r _ _ _ _ dif cross bad

theorem strict_cut {rows a b} (q : OpenPair rows a b) :
    (∀ d, Silent (rows ++ [a]) d → Silent rows d) ∧
    ∃ d, Silent rows d ∧ ¬ Silent (rows ++ [a]) d := by
  obtain ⟨d,h,u⟩ := genuine q
  exact ⟨fun _ z _ v => z _ (List.mem_append_left _ v),
    d,h,fun z => Bool.noConfusion (u.symm.trans (z a (by simp)))⟩

end
end Audit.Anchor
