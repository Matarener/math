import MCSPAudit.YRule
namespace Audit.Anchor
open Program Cut Packing Repair O11 IR X7 Comp Classical
noncomputable section

structure State where
  f : Nat → Signal
  rows : Forms
  C : Nat
  B : Nat

def put (f : Nat → Signal) (i : Nat) (a : Signal) := fun j => if j = i then a else f j
def charge (k : Bool) (rows : Forms) (a b : Signal) :=
  if k = false ∧ OpenPair rows a b then 1 else 0

def move (t : Tap) (p : Prog) (x : Bits) (z : State) : Inst → State
  | .ask q => ⟨put z.f q.dst blank, z.rows ++ (t p).map z.f, z.C, z.B⟩
  | .bin g =>
    let a := z.f g.left.src
    let b := z.f g.right.src
    let c := result z.rows g.isAnd (g.left.read x) (g.right.read x) a b
    let u := test z.rows g.isAnd a b
    ⟨put z.f g.dst c,z.rows ++ u,z.C + charge g.isAnd z.rows a b,z.B + u.length⟩

def walk (t : Tap) : Prog → Bits → State → State
  | [],_,z => z
  | g::p,x,z => walk t p (tick g x) (move t p x z g)

def finish (o : Wire) (z : State) := z.rows ++ [z.f o.src]

theorem meter (t : Tap) (p : Prog) (x : Bits) (z : State) :
    let w := walk t p x z
    w.rows.length + z.B = z.rows.length + width t p + w.B ∧
    w.B ≤ z.B + O11.A p ∧ w.C ≤ z.C + O11.X p := by
  induction p generalizing x z with
  | nil => simp [walk,width,O11.A,O11.X,ordinary,ands,xors]
  | cons g p ih =>
    have h := ih (tick g x) (move t p x z g)
    dsimp only [walk] at *
    cases g with
    | ask q =>
      simp only [move,List.length_append,List.length_map,width,O11.A,O11.X,ordinary] at h ⊢
      omega
    | bin g =>
      have cost : O11.A (.bin g::p) = O11.A p + g.isAnd.toNat ∧
          O11.X (.bin g::p) = O11.X p + (!g.isAnd).toNat := by
        cases e : g.isAnd <;> simp [O11.A,O11.X,ordinary,ands,xors,e]
      have pay : (test z.rows g.isAnd (z.f g.left.src) (z.f g.right.src)).length ≤ g.isAnd.toNat ∧
          charge g.isAnd z.rows (z.f g.left.src) (z.f g.right.src) ≤ (!g.isAnd).toNat := by
        unfold charge test
        cases g.isAnd <;> simp <;> split <;> simp
      simp only [move,List.length_append,width] at h ⊢
      omega

theorem sub (t : Tap) (p : Prog) (x : Bits) (z : State) :
    z.rows ⊆ (walk t p x z).rows := by
  induction p generalizing x z with
  | nil => exact List.Subset.refl _
  | cons g p ih =>
    apply List.Subset.trans _ (ih (tick g x) (move t p x z g))
    cases g <;> exact fun _ h => List.mem_append_left _ h

end
end Audit.Anchor
