import MCSPAudit.ZDemand
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical

def chargeG (pay : Bits → Op → Bool) : Prog → Bits → Nat
  | [],_ => 0
  | .bin g::p,k => (pay k g).toNat + chargeG pay p (updateK k (.bin g))
  | .ask q::p,k => chargeG pay p (updateK k (.ask q))

def saveX := chargeG fun k g => !g.isAnd && flagged k g
def saveA := chargeG fun k g => g.isAnd && flagged k g
def twice := chargeG both
def twiceX := chargeG fun k g => !g.isAnd && both k g
def keepX := chargeG fun k g => !g.isAnd && !flagged k g

def freePorts (t : Tap) (o : Wire) : Prog → Bits → Nat
  | [],k => (k o.src).toNat
  | .bin g::p,k => freePorts t o p (updateK k (.bin g))
  | .ask q::p,k => (t p).countP k + freePorts t o p (updateK k (.ask q))

theorem balance (t : Tap) (o : Wire) (p : Prog) (k : Bits) :
    hits t o p k = saveX p k + saveA p k + twice p k + freePorts t o p k ∧
    freePorts t o p k ≤ IR.width t p + 1 ∧
    twice p k ≤ saveX p k + saveA p k ∧ twiceX p k ≤ twice p k ∧
    keepX p k + saveX p k = X p := by
  induction p generalizing k with
  | nil => cases e : k o.src <;>
      simp [hits,freePorts,saveX,saveA,keepX,twiceX,twice,chargeG,IR.width,X,xors,ordinary,e]
  | cons a p ih =>
    have u := ih (updateK k a)
    unfold saveX saveA keepX twice twiceX at *
    cases a with
    | ask q =>
      have le : (t p).countP k ≤ (t p).length := List.countP_le_length
      simp only [chargeG,freePorts,hits,args,IR.width,X,ordinary] at u ⊢
      omega
    | bin g =>
      have eq : X (.bin g::p) = X p + (!g.isAnd).toNat := by
        cases h : g.isAnd <;> simp [X,ordinary,xors,h]
      rw [eq]
      simp only [hits,freePorts,args,chargeG,IR.width,flagged,both,List.countP_cons,List.countP_nil]
      simp [flagged,both] at u
      cases g.isAnd <;> cases k g.left.src <;> cases k g.right.src <;> simp <;> omega

theorem compensated {U t W B p} (a : AllRank U W B p id) (tr : Tracks U t p id [])
    (o : Wire) (w : Guesses) :
    fixedLeaves t o w p 0 0 id ≤ W * countNew U p id [] + 1 +
      2*(saveX p zero + saveA p zero) := by
  rw [billed]
  have h := balance t o p zero
  have := traffic a tr
  omega

end Audit.Comp
