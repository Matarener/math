import MCSPAudit.OForest
namespace Audit.O11
open Program Cut Packing Repair

theorem uses_fix (s : Env) (l : Row) (k : Nat) :
    uses k (fixArgs s l) = l.count k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [fixArgs,uses,List.map_cons,List.sum_cons,Raw.refs,List.count_cons] at *
    rw [ih]; by_cases e : a = k <;> simp [e,Ne.symm,Nat.add_comm]

theorem refs (o : Wire) (w : Guesses) (p : Prog) (i j : Nat) (s : Env) (k : Nat) :
    uses k (growForest o w p i j s) = (usesIn o p).count k := by
  induction p generalizing s i j with
  | nil => simp [uses,growForest,usesIn,Raw.refs,List.count_cons]
  | cons a p ih =>
    have e : (unusedBy a.dst (usesIn o p)).count k =
        if a.dst = k then 0 else (usesIn o p).count k := by
      split
      next h => exact List.count_eq_zero.mpr (by simp [unusedBy,h])
      next h => exact List.count_filter (by simp [Ne.symm h])
    rw [usesIn,List.count_append,e]
    cases a with
    | bin g =>
      rw [growForest,uses_insert,ih]
      simp only [Inst.args,Inst.dst,pinCount,List.count_cons,List.count_nil]
      simp [Nat.add_comm]
    | ask q =>
      rw [growForest,lock]
      have add (t u : Grove) : uses k (t++u) = uses k t + uses k u := by simp [uses]
      rw [add,uses_fix]
      simp only [Inst.args,Inst.dst]
      congr 1
      have h (b : Link) (t : Grove) : uses k ((.stop b,⟨b.truth,none⟩)::t) = uses k t := by
        simp [uses,Raw.refs]
      rw [h,uses_plug,ih]
      simp [Raw.refs]

theorem ordinary_meter (m : Meter) (o : Wire) (w : Guesses) (p : Prog)
    (g : Op) (i j : Nat) (s : Env) (x y : Bits) :
    m.sum x y (s x) (s y) (growForest o w (.bin g::p) i j s) =
    m.sum x y (step g (s x)) (step g (s y))
      (growForest o w p (i+1) (j+1) (fun z => step g (s z))) +
    gateFee m g (s x) (s y) + if fan o (.bin g) p = 1 then 0 else
      fan o (.bin g) p * m.leaf (hintW w i (.bin g) s) + m.target (hintW w i (.bin g) s) := by
  have a := sum_insert m x y s j g (fun _ => w i)
    (growForest o w p (i+1) (j+1) (fun z => step g (s z)))
  rw [refs,link_true] at a
  exact a

theorem meter_fixed (m : Meter) (c : Nat) (h : ∀ t, m.target ⟨t,none⟩ = c)
    (s : Env) (x y : Bits) (l : Row) :
    m.sum x y (s x) (s y) (fixArgs s l) = l.length*c := by
  induction l with
  | nil => simp [fixArgs,Meter.sum]
  | cons a l ih =>
    unfold fixArgs at *
    rw [List.map_cons,Meter.sum,Meter.tree,h,ih,List.length_cons,Nat.succ_mul]; omega

theorem oracle_meter (m : Meter) (c : Nat) (h : ∀ t, m.target ⟨t,none⟩ = c)
    (o : Wire) (w : Guesses) (p : Prog) (q : Query) (i j : Nat) (s : Env) (x y : Bits) :
    m.sum x y (s x) (s y) (growForest o w (.ask q::p) i j s) =
    m.sum x y (tick (.ask q) (s x)) (tick (.ask q) (s y))
      (growForest o w p (i+1) j (fun z => tick (.ask q) (s z))) +
    (fan o (.ask q) p+1) * m.leaf (answer o w q p i s) + (q.args.length+1)*c := by
  have eq (z) : write (s z) q.dst (Raw.eval z z (s z) (.stop (answer o w q p i s))) =
      tick (.ask q) (s z) := by rw [Raw.eval,Link.self]; rfl
  rw [growForest,lock,sum_app,meter_fixed m c h,Meter.sum,Meter.tree,h,sum_plug,eq,eq,refs,Meter.tree]
  unfold fan
  simp only [Inst.dst,Nat.succ_mul]; omega

end Audit.O11
