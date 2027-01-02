import MCSPAudit.SAFrequency
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

abbrev Op2 := Bool → Bool → Bool
def start (inputs : List Bits) :=
  zero :: (fun _ => true) :: (inputs ++ inputs.map (fun x i => !(x i)))

inductive History (base : List Bits) : List Bits → Prop
  | nil : History base []
  | step {l a b} (g : Op2) : History base l → a ∈ l ++ base → b ∈ l ++ base →
      History base (gate g a b :: l)

variable {U V : Bank} {k : Nat} {base l : List Bits}

theorem history (c : Build U V k) (h : History base l)
    (m : ∀ x, U x → x ∈ l ++ base) :
    ∃ q, History base q ∧ q.length ≤ k+l.length ∧ ∀ x, V x → x ∈ q ++ base := by
  induction c generalizing l with
  | nil => exact ⟨_,h,by simp,m⟩
  | next g a b _ ih =>
    obtain ⟨q,t,e,r⟩ := ih (.step g h (m _ a) (m _ b)) (by
      rintro x (hx|rfl)
      · exact List.mem_cons_of_mem _ (m x hx)
      · exact List.mem_cons_self)
    exact ⟨q,t,by simp at e; omega,r⟩
  | pad _ ih =>
    obtain ⟨q,t,e,r⟩ := ih h m
    exact ⟨q,t,by omega,r⟩

structure State where
  memo : List Bits
  stack : List Bits
  refs : Row

abbrev Token := Option Op2

def execute (base : List Bits) (a : State) (op : Token) : State :=
  match op, a.stack, a.refs with
  | none, stack, i::is =>
    ⟨a.memo,((a.memo ++ base)[i]?.getD zero)::stack,is⟩
  | some g, y::x::stack, refs =>
    ⟨gate g x y::a.memo,gate g x y::stack,refs⟩
  | _,_,_ => a

def program (base : List Bits) (ops : List Token) (a : State) :=
  ops.foldl (execute base) a

theorem append_prog (base : List Bits) (p q : List Token) (a : State) :
    program base (p ++ q) a = program base q (program base p a) :=
  List.foldl_append

def Encodes (base l m : List Bits) (x : Bits) :=
  ∃ (d : List Bits) (p : List Token) (v : Row),
    d ⊆ l ∧ (d ++ m).Nodup ∧ p.length = 2*d.length+1 ∧ v.length = d.length+1 ∧ p.countP Option.isSome = d.length ∧
    (∀ i ∈ v, i < d.length + m.length + base.length) ∧
    ∀ stack refs, program base p ⟨m,stack,v ++ refs⟩ = ⟨d ++ m,x::stack,refs⟩

theorem reference {x m} (nd : List.Nodup m) (hx : x ∈ m ++ base) :
    Encodes base l m x := by
  obtain ⟨i,b,rfl⟩ := List.mem_iff_getElem.mp hx
  refine ⟨[],[none],[i],by simp,by simpa using nd,rfl,rfl,rfl,?_,?_⟩
  · simpa using b
  intro stack refs
  simp [program,execute,List.getElem?_eq_getElem b]

end Audit.Sampling
