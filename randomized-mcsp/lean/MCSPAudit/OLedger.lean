import MCSPAudit.OMeter
import MCSPAudit.OPhysical
namespace Audit.O11
open Program Cut Packing Repair
theorem grove_counts (o : Wire) (w : Guesses) (x y : Bits) (p : Prog) (i j : Nat)
    (s : Env) (live : O11.live o p) :
    let ts := growForest o w p i j s
    (inputs x).sum x x (s x) (s x) ts ≤ 2*mistakesAt o w x p i s ∧
    (roots x).sum x x (s x) (s x) ts ≤ mistakesAt o w x p i s ∧
    Repair.pins.sum x x (s x) (s x) ts ≤ 3*queries p ∧ excepts.sum x x (s x) (s x) ts = 1+arity p+queries p ∧
    Repair.losses.sum x y (s x) (s y) ts = O11.losses p (s x) (s y) := by
  induction p generalizing i j s with
  | nil => simp [growForest,queries,arity,Meter.sum,Meter.tree,inputs,roots,Repair.pins,excepts,Repair.losses,pin,err,mistakesAt,O11.losses]
  | cons a p ih =>
    cases a with
    | bin g =>
      have rest := ih (i+1) (j+1) (fun z => step g (s z)) live.2
      have pos := live.1
      have free : pin (hintW w i (.bin g) s) = 0 := rfl
      have le (d a : Nat) (hd : 0 < d) (ne : d ≠ 1) :
          d*a ≤ 2*((d-1)*a) ∧ a ≤ (d-1)*a := by
        rw [← Nat.mul_assoc]
        exact ⟨Nat.mul_le_mul_right _ (by omega),
          by simpa using Nat.mul_le_mul_right a (show 1 ≤ d-1 by omega)⟩
      simp only [ordinary_meter,mistakesAt,O11.losses,wt,inc,queries,arity,show tick (.bin g) = step g from rfl]
      simp only [inputs,roots,Repair.pins,excepts,Repair.losses,free,gateFee,zeroGate,
        Nat.mul_zero,Nat.add_zero] at rest ⊢
      by_cases e : fan o (.bin g) p = 1
      · simp only [e,if_true,Nat.sub_self,Nat.zero_mul] at *
        omega
      · have := le _ (err x (hintW w i (.bin g) s)) pos e
        simp only [e,if_false]
        omega
    | ask q =>
      have rest := ih (i+1) j (fun z => tick (.ask q) (s z)) live.2
      have u : (fan o (.ask q) p+1)*err x (answer o w q p i s) ≤
          2*(wt o (.ask q) p *err x (hintW w i (.ask q) s)) := by
        by_cases e : fan o (.ask q) p ≤ 2
        · simp [answer,e,err]
        · have a : answer o w q p i s = hintW w i (.ask q) s := by simp [answer,hintW,e]
          rw [a,← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by unfold wt;omega)
      have l : (fan o (.ask q) p+1)*pin (answer o w q p i s) ≤ 3 := by
        by_cases e : fan o (.ask q) p ≤ 2
        · simp [pin,answer,e]
        · simp [pin,answer,e]
      dsimp only
      rw [oracle_meter (inputs x) 0 (fun _=>rfl), oracle_meter (roots x) 0 (fun _=>rfl),
        oracle_meter Repair.pins 0 (fun _=>rfl),oracle_meter excepts 1 (fun _=>rfl),
        oracle_meter Repair.losses 0 (fun _=>rfl)]
      simp only [mistakesAt,O11.losses,inc,queries,arity,inputs,roots,Repair.pins,
        excepts,Repair.losses,Nat.mul_zero,Nat.mul_one] at rest ⊢
      omega

def H0 (o : Wire) (p : Prog) (w : Guesses) (B : Nat) :=
  (prepared11 o p w B).length - (initial11 o p w).length
def H11 (o : Wire) (p : Prog) (w : Guesses) (B : Nat) :=
  H0 o p w B + arity p + 2*queries p

theorem accounts11 (o : Wire) (p : Prog) (w : Guesses) (live : O11.live o p)
    {B : Nat} (pos : 0 < B) (x y : Bits) :
    let ts := prepared11 o p w B
    (inputs x).sum x x x x ts ≤ 2*U0 o p w x ∧
    (roots x).sum x x x x ts ≤ U0 o p w x ∧
    Repair.pins.sum x x x x ts ≤ H11 o p w B ∧
    excepts.sum x x x x ts ≤ H11 o p w B + 1 ∧
    Repair.losses.sum x y x y ts = O11.losses p x y := by
  let ts := initial11 o p w
  have h := grove_counts o w x y p 0 0 id live
  have a := (paid_split x x (m := inputs x) (c := 0) (fun _ => rfl) pos ts).2
  have b := (paid_split x x (m := roots x) (c := 0) (fun _ => rfl) pos ts).2
  have d := (paid_split x x (m := Repair.pins) (c := 1) (fun _ => rfl) pos ts).2
  have e := (paid_split x x (m := excepts) (c := 1) (fun _ => rfl) pos ts).2
  have f := (paid_split x y (m := Repair.losses) (c := 0) (fun _ => rfl) pos ts).2
  have := (split_cost p).2.1
  simp only [U0,H11,H0,prepared11,ts,initial11,id_eq,Nat.mul_zero,Nat.mul_one] at *
  omega

end Audit.O11
