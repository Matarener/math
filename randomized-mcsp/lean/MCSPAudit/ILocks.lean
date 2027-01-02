import MCSPAudit.IForest
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

/-- Cost still missing from a purely rank-linear proof. Only uses surviving
in the cut forest count. Dependent queries have no direct input targets. -/
def fixedLeaves (t : Tap) (o : Wire) (w : Guesses) : Prog → Nat → Nat → Env → Nat
  | [],_,_,_ => 0
  | .bin g::p,i,j,s => fixedLeaves t o w p (i+1) (j+1) (fun x => step g (s x))
  | .ask q::p,i,j,s =>
    let v := advance s (.ask q)
    uses q.dst (grove t o w p (i+1) j v) + fixedLeaves t o w p (i+1) j v

theorem exact_locks (t : Tap) (o : Wire) (w : Guesses) (p : Prog)
    (i j : Nat) (s : Env) (x : Bits) :
    excepts.sum x x (s x) (s x) (grove t o w p i j s) = width t p + 1 ∧
    Repair.pins.sum x x (s x) (s x) (grove t o w p i j s) = fixedLeaves t o w p i j s := by
  induction p generalizing s i j with
  | nil => simp [grove,excepts,Repair.pins,width,fixedLeaves,Meter.sum,Meter.tree,pin]
  | cons g p ih =>
    cases g with
    | bin g =>
      let ts := grove t o w p (i+1) (j+1) (fun z => step g (s z))
      have eq (m : Meter) := sum_insert m x x s j g (fun _ => w i) ts
      have h := ih (i+1) (j+1) (fun z => step g (s z))
      rw [grove,width,fixedLeaves]
      have e : hintW w i (.bin g) s = link (fun _ => w i) j g s := by rw [link_true]; rfl
      rw [e,eq,eq]
      simp [excepts,Repair.pins,link,ts,gateFee,zeroGate,pin] at h ⊢
      exact h
    | ask q =>
      have h := ih (i+1) j (advance s (.ask q))
      rw [grove,width,fixedLeaves,sum_app,sum_app,meter_fixed excepts 1 (fun _ => rfl),
        meter_fixed Repair.pins 0 (fun _ => rfl),sum_plug,sum_plug]
      have eq : write (s x) q.dst (Raw.eval x x (s x) (.stop ⟨signal s (.ask q),none⟩)) =
          advance s (.ask q) x := rfl
      rw [eq,h.1,h.2]
      simp [Meter.tree,excepts,Repair.pins,pin,Nat.add_comm]; omega

theorem affine {U t p} (tr : Tracks U t p id []) (o : Wire) (w : Guesses)
    {B : Nat} (pos : 0 < B) (x : Bits) (hx : U x) :
    let ts := grove t o w p 0 0 id
    let ps := splitAll B ts
    let H := ps.length-ts.length
    B*H ≤ S p ∧
    excepts.sum x x x x ps = width t p+1+H ∧
    Repair.pins.sum x x x x ps = fixedLeaves t o w p 0 0 id+H ∧
    (inventory ps).Perm (source (ordinary p) 0) ∧
    ∀ y, U y → (∀ part ∈ prune x (forest x ps), part.holds x y) →
      eval o p y = eval o p x := by
  intro ts ps H
  have a := split_spec pos ts
  have b := a.perm.trans (inventory_ok t o w p 0 0 id)
  have u := IR.anchor t o w p 0 0 id x
  obtain ⟨e,l⟩ := exact_locks t o w p 0 0 id x
  refine ⟨?_,?_,?_,b,?_⟩
  · have n : (inventory ts).length = S p := by
      rw [show ts = grove t o w p 0 0 id from rfl,(inventory_ok t o w p 0 0 id).length_eq]
      have r := congrArg List.length (numbers (ordinary p) 0)
      simpa using r
    have k := a.budget
    rw [n] at k
    unfold H ps
    rw [Nat.mul_sub]; omega
  · exact ((paid_split x x (m := excepts) (c := 1) (fun _ => rfl) pos ts).2).trans
      (by rw [Nat.mul_one]; exact congrArg (· + H) e)
  · exact ((paid_split x x (m := Repair.pins) (c := 1) (fun _ => rfl) pos ts).2).trans
      (by rw [Nat.mul_one]; exact congrArg (· + H) l)
  · intro y hy holds
    exact IR.recover tr o w 0 0 x y hx hy (by simp)
      (a.recover x y (glue x y _ (a.self x u) (restore x y _ holds)))

end Audit.IR
