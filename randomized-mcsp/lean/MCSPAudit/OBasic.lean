import MCSPAudit.XRandom
namespace Audit.O11
open Program Cut Packing Repair

/-- A deterministic one-bit oracle instruction. Argument wires may repeat.
Pin signs can be absorbed into fn. The destination may overwrite a source. -/
structure Query where
  dst : Nat
  args : Row
  pos : 0 < args.length
  fn : List Bool → Bool

inductive Inst where
  | bin (g : Op)
  | ask (q : Query)
abbrev Prog := List Inst
def Inst.dst : Inst → Nat
  | .bin g => g.dst
  | .ask q => q.dst
def Inst.args : Inst → Row
  | .bin g => [g.left.src,g.right.src]
  | .ask q => q.args
def val : Inst → Bits → Bool
  | .bin g,x => out g x
  | .ask q,x => q.fn (q.args.map x)
def tick (g : Inst) (x : Bits) := write x g.dst (val g x)
def eval (o : Wire) : Prog → Bits → Bool
  | [],x => o.read x
  | g::p,x => eval o p (tick g x)
def ordinary : Prog → List Op
  | [] => []
  | .bin g::p => g::ordinary p
  | .ask _::p => ordinary p
def S (p : Prog) := (ordinary p).length
def A (p : Prog) := ands (ordinary p)
def X (p : Prog) := xors (ordinary p)
def queries : Prog → Nat
  | [] => 0
  | .bin _::p => queries p
  | .ask _::p => queries p + 1
def arity : Prog → Nat
  | [] => 0
  | .bin _::p => arity p
  | .ask q::p => q.args.length + arity p
def excess : Prog → Nat
  | [] => 0
  | .bin _::p => excess p
  | .ask q::p => q.args.length - 1 + excess p
def toll : Inst → Nat
  | .bin _ => 0
  | .ask q => q.args.length-1
def inc : Inst → Bits → Bits → Nat
  | .bin g,x,y => lost g (x g.left.src) (x g.right.src) (y g.left.src) (y g.right.src)
  | .ask _,_,_ => 0
def losses : Prog → Bits → Bits → Nat
  | [],_,_ => 0
  | g::p,x,y => inc g x y + losses p (tick g x) (tick g y)
def usesIn (o : Wire) : Prog → Row
  | [] => [o.src]
  | g::p => g.args ++ unusedBy g.dst (usesIn o p)
def fan (o : Wire) (g : Inst) (p : Prog) := (usesIn o p).count g.dst
def live (o : Wire) : Prog → Prop
  | [] => True
  | g::p => 0 < fan o g p ∧ live o p
def wt (o : Wire) (g : Inst) (p : Prog) := fan o g p - 1
def W (o : Wire) : Prog → Nat
  | [] => 0
  | g::p => wt o g p + W o p
def GD (o : Wire) : Prog → Bits → Bits → Nat
  | [],_,_ => 0
  | g::p,x,y => wt o g p * diff (val g x) (val g y) + GD o p (tick g x) (tick g y)
def Dcost : Prog → Bits → Bits → Nat
  | [],_,_ => 0
  | g::p,x,y => dist g.args x y + Dcost p (tick g x) (tick g y)
def changedOut : Prog → Bits → Bits → Nat
  | [],_,_ => 0
  | g::p,x,y => diff (val g x) (val g y) + changedOut p (tick g x) (tick g y)

theorem split_cost (p : Prog) : X p + A p = S p ∧ excess p + queries p = arity p ∧
    S p + queries p = p.length := by
  refine ⟨(costs ⟨0,false⟩ (ordinary p) zero).2,?_⟩
  induction p with
  | nil => simp [S,ordinary,excess,queries,arity]
  | cons g p ih =>
    unfold S at *
    cases g with
    | bin g => simp only [ordinary,queries,excess,arity,List.length_cons]; omega
    | ask q => have := q.pos; simp only [ordinary,queries,excess,arity,List.length_cons]; omega

theorem fees (g : Inst) (p : Prog) :
    excess (g::p) = toll g + excess p ∧
    S (g::p) + arity (g::p) = S p + arity p + g.args.length - 1 + (queries (g::p)-queries p) ∧
    S (g::p)+excess (g::p)+1 = S p + excess p + g.args.length := by
  cases g with
  | bin g => simp [S,ordinary,arity,Inst.args,queries,excess,toll]; omega
  | ask q => have := q.pos; simp [S,ordinary,arity,Inst.args,queries,excess,toll]; omega

theorem same_val (g : Inst) (x y : Bits) (e : ∀ i ∈ g.args, x i = y i) :
    val g x = val g y := by
  cases g with
  | bin g => simp [val,out,e g.left.src (by simp [Inst.args]),e g.right.src (by simp [Inst.args])]
  | ask q => exact congrArg q.fn (List.map_congr_left e)

end Audit.O11
