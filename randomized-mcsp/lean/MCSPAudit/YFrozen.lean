import MCSPAudit.YTrial
namespace Audit.Anchor
open Program Cut Packing Repair O11 IR X7 Comp Classical
noncomputable section

theorem saved {k : Bits} {z : State} (mark : Comp.Marked k z.f) (t : Tap) (p : Prog) (x : Bits) :
    let w := walk t p x z
    w.B + saveA p k ≤ z.B + O11.A p ∧ w.C + saveX p k ≤ z.C + O11.X p := by
  induction p generalizing k x z with
  | nil => simp [walk,O11.A,O11.X,ordinary,ands,xors,saveA,saveX,chargeG]
  | cons g p ih =>
    have v : Comp.Marked (updateK k g) (move t p x z g).f := by
      cases g with
      | ask q => exact next_mark mark (.ask q) blank (fun _ => rfl)
      | bin g => exact next_mark mark (.bin g) _ (by simp [updateK,write,Inst.dst])
    have h := ih v (tick g x)
    dsimp only [walk] at *
    unfold saveA saveX at *
    cases g with
    | ask q => exact h
    | bin g =>
      let a := z.f g.left.src
      let b := z.f g.right.src
      have m : OpenPair z.rows a b → flagged k g = false := by
        intro op
        apply Bool.eq_false_iff.mpr
        intro e
        rcases Bool.or_eq_true_iff.mp e with u|u
        · exact op.1 (by simp [Vanish,a,mark _ u,blank])
        · exact op.2.1 (by simp [Vanish,b,mark _ u,blank])
      have pay :
          (test z.rows g.isAnd a b).length + (g.isAnd && flagged k g).toNat ≤ g.isAnd.toNat ∧
          charge g.isAnd z.rows a b + (!g.isAnd && flagged k g).toNat ≤ (!g.isAnd).toNat := by
        by_cases v : OpenPair z.rows a b
        · cases g.isAnd <;> simp [charge,test,v,m v]
        · cases g.isAnd <;> cases flagged k g <;> simp [charge,test,v]
      have cost : O11.A (.bin g::p) = O11.A p + g.isAnd.toNat ∧
          O11.X (.bin g::p) = O11.X p + (!g.isAnd).toNat := by
        cases e : g.isAnd <;> simp [O11.A,O11.X,ordinary,ands,xors,e]
      unfold a b at pay
      simp only [move,chargeG] at h ⊢
      omega

theorem after_freeze (ids J t p x) :
    let w := stats ids J t p x
    w.B + saveA p zero ≤ O11.A p ∧ w.C + saveX p zero ≤ O11.X p ∧
      9*saveA p zero + 4*saveX p zero ≤ creditA ids J t p x := by
  have h := saved (z := start ids J) (k := zero) (by simp [Comp.Marked,zero]) t p x
  change (stats ids J t p x).B + saveA p zero ≤ 0 + O11.A p ∧
    (stats ids J t p x).C + saveX p zero ≤ 0 + O11.X p at h
  unfold creditA
  dsimp only at *
  omega

end
end Audit.Anchor
