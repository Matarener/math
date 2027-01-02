import MCSPAudit.IJoint
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical

def args (t : Tap) : Inst → Prog → Row
  | .bin g,_ => [g.left.src,g.right.src]
  | .ask _,p => t p
def demandT (t : Tap) (o : Wire) : Prog → Row
  | [] => [o.src]
  | a::p => args t a p ++ unusedBy a.dst (demandT t o p)

theorem read_count (t : Tap) (o : Wire) (w : Guesses) (p : Prog) (i j : Nat) (s : Env) (k : Nat) :
    uses k (IR.grove t o w p i j s) = (demandT t o p).count k := by
  induction p generalizing s i j with
  | nil => simp [uses,IR.grove,demandT,Raw.refs,List.count_cons]
  | cons a p ih =>
    have e : (unusedBy a.dst (demandT t o p)).count k =
        if a.dst = k then 0 else (demandT t o p).count k := by
      split
      next h => exact List.count_eq_zero.mpr (by simp [unusedBy,h])
      next h => exact List.count_filter (by simp [Ne.symm h])
    rw [demandT,List.count_append,e]
    cases a with
    | bin g =>
      rw [IR.grove,uses_insert,ih]
      simp only [args,Inst.dst,pinCount,List.count_cons,List.count_nil]
      simp [Nat.add_comm]
    | ask q =>
      rw [IR.grove]
      have add (t u : Grove) : uses k (t++u) = uses k t + uses k u := by simp [uses]
      rw [add,uses_fix]
      simp only [args,Inst.dst]
      congr 1
      rw [uses_plug,ih]
      simp [Raw.refs]


def flagged (k : Bits) (g : Op) := k g.left.src || k g.right.src
def both (k : Bits) (g : Op) := k g.left.src && k g.right.src
def updateK (k : Bits) : Inst → Bits
  | .bin g => write k g.dst false
  | .ask q => write k q.dst true
def hits (t : Tap) (o : Wire) : Prog → Bits → Nat
  | [],k => (k o.src).toNat
  | a::p,k => (args t a p).countP k + hits t o p (updateK k a)

theorem count_write (l : Row) (j : Nat) (b : Bool) (k : Bits) :
    l.countP (write k j b) = (unusedBy j l).countP k + l.count j * b.toNat := by
  induction l with
  | nil => simp [unusedBy]
  | cons i l ih =>
    unfold unusedBy at *
    rw [List.countP_cons,ih,List.count_cons,List.filter_cons]
    by_cases h : i = j
    · subst i; cases b <;> simp [write] <;> omega
    · simp [h,write,List.countP_cons]; omega

theorem account (t : Tap) (o : Wire) (w : Guesses) (p : Prog)
    (i j : Nat) (s : Env) (k : Bits) :
    hits t o p k = fixedLeaves t o w p i j s + (demandT t o p).countP k := by
  induction p generalizing i j s k with
  | nil => simp [fixedLeaves,demandT,hits]; cases k o.src <;> simp
  | cons a p ih =>
    rw [hits,demandT,List.countP_append]
    cases a with
    | bin g =>
      rw [fixedLeaves,ih (i+1) (j+1) (fun x => step g (s x)),updateK,count_write]
      simp [Inst.dst]; omega
    | ask q =>
      rw [fixedLeaves,ih (i+1) j (advance s (.ask q)),updateK,count_write]
      simp only [Inst.dst,read_count,Bool.toNat_true,Nat.mul_one]; omega

theorem billed (t : Tap) (o : Wire) (w : Guesses) (p : Prog) :
    fixedLeaves t o w p 0 0 id = hits t o p zero := by
  rw [account t o w p 0 0 id]; simp [zero]

end Audit.Comp
