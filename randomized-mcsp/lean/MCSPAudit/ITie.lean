import MCSPAudit.IXor
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

def binOut : Prog → Bits → Bits → Nat
  | [],_,_ => 0
  | .bin g::p,x,y => diff (out g x) (out g y) + binOut p (step g x) (step g y)
  | .ask q::p,x,y => binOut p (tick (.ask q) x) (tick (.ask q) y)
def binPins : Prog → Bits → Bits → Nat
  | [],_,_ => 0
  | .bin g::p,x,y => dist (Inst.bin g).args x y + binPins p (step g x) (step g y)
  | .ask q::p,x,y => binPins p (tick (.ask q) x) (tick (.ask q) y)
def side (a : Nat) (c : Bool) (d x y : Bits) := if c ^^ d a then y else x
def ties (a : Nat) (f : Nat → Nat) (l : Row) (_x _y : Bits) :=
  star (a :: l.map f)

theorem ties_cost (a : Nat) (f : Nat → Nat) (l : Row) (x y : Bits) :
    (ties a f l x y).length = l.length ∧
    (Packing.pins (ties a f l x y)).length = 2*l.length := by
  simpa [ties] using star_len (a::l.map f)

theorem tie_reply {U t s h q p}
    (tr : Tracks U t (.ask q::p) s h) (a : Nat) (f : Nat → Nat)
    (c : Bool) (d x y m : Bits) (hx : U x) (hy : U y) (hm : U m)
    (eq : s m = mix c d f (s x) (s y))
    (past : ∀ g ∈ h, g m = g (side a c d x y))
    (ok : solves c (ties a f (t p) (s x) (s y)) d) :
    signal s (.ask q) m = signal s (.ask q) (side a c d x y) ∧
    advance s (.ask q) m = mix c d (upd (.ask q) f a)
      (advance s (.ask q) x) (advance s (.ask q) y) := by
  have same : signal s (.ask q) m = signal s (.ask q) (side a c d x y) := by
    apply byContradiction
    intro ne
    have hu : U (side a c d x y) := by unfold side; split <;> assumption
    have amb : Amb U h (signal s (.ask q)) := ⟨m,_,hm,hu,past,ne⟩
    have e : t p = q.args := tr.1.trans (if_pos amb)
    obtain ⟨b,hb⟩ := star_one _ _ _ ok
    apply ne
    apply same_val
    intro i hi
    have u : d a = b := hb _ List.mem_cons_self
    have v : d (f i) = b := hb _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (show i ∈ t p from e.symm ▸ hi)))
    rw [eq,mix,pick,side,u,v]
    split <;> rfl
  refine ⟨same,?_⟩
  funext i
  by_cases e : i = q.dst
  · simp only [advance,tick,write,mix,upd,Inst.dst,e,if_true]
    change signal s (.ask q) m = _
    rw [same,side,pick]; split <;> rfl
  · simp only [advance,tick,write,mix,upd,Inst.dst,if_neg e]
    exact congrFun eq i

theorem dom_ask (q : Query) (f : Nat → Nat) (a : Nat) {x y v}
    (ha : a ∈ v) (h : domain x y f v) :
    domain (tick (.ask q) x) (tick (.ask q) y) (upd (.ask q) f a) v := by
  intro j ne
  by_cases e : j = q.dst
  · simpa [upd,e,Inst.dst] using ha
  · simp only [tick,write,Inst.dst,if_neg e] at ne
    simpa [upd,Inst.dst,e] using h j ne

end Audit.IR
