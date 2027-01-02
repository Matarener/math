import MCSPAudit.ZBalance
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical

def retain (k : Bits) (l : Row) := l.filter fun i => !(k i)
def outs (t : Tap) : Inst → Prog → Row
  | .bin g,_ => if g.isAnd then [g.left.src,g.right.src] else []
  | .ask _,p => t p
def dif : Inst → Bits → Bits
  | .bin g,d => lin g d
  | .ask q,d => write d q.dst false

def compact (t : Tap) (o : Wire) : Prog → Bits → Bits → List Bool
  | [],k,d => (retain k [o.src]).map d
  | a::p,k,d => (retain k (outs t a p)).map d ++
      compact t o p (updateK k a) (dif a d)

def portsKept (t : Tap) (o : Wire) : Prog → Bits → Nat
  | [],k => (retain k [o.src]).length
  | a::p,k => (retain k (outs t a p)).length + portsKept t o p (updateK k a)

theorem compact_len (t : Tap) (o : Wire) (p : Prog) (k d : Bits) :
    (compact t o p k d).length = portsKept t o p k := by
  induction p generalizing k d <;> simp_all [compact,portsKept]

theorem ret_len (k : Bits) (l : Row) :
    (retain k l).length + l.countP k = l.length := by
  induction l with
  | nil => simp [retain]
  | cons i l ih =>
    unfold retain at *
    rw [List.countP_cons,List.filter_cons,List.length_cons]
    cases k i <;> simp <;> omega

theorem exact_ports (t : Tap) (o : Wire) (p : Prog) (k : Bits) :
    portsKept t o p k + hits t o p k =
      2*O11.A p + IR.width t p + 1 + saveX p k + twiceX p k := by
  induction p generalizing k with
  | nil => cases e : k o.src <;> simp [portsKept,hits,retain,e,O11.A,ordinary,ands,IR.width,saveX,twiceX,chargeG]
  | cons a p ih =>
    have u := ih (updateK k a)
    rw [portsKept,hits]
    have d := ret_len k (outs t a p)
    cases a with
    | ask q =>
      simp only [outs,args,O11.A,ordinary,IR.width,saveX,twiceX,chargeG] at u d ⊢
      omega
    | bin g =>
      simp only [saveX,twiceX,chargeG,flagged,both,IR.width,O11.A,ordinary,ands] at u ⊢
      cases h : g.isAnd <;> simp [args,outs,h,retain] at u d ⊢ <;>
        cases el : k g.left.src <;> cases er : k g.right.src <;>
          simp [el,er] at * <;> omega

end Audit.Comp
