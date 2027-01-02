import MCSPAudit.GateWeights
namespace Audit.Spec
open Packing Program Repair Cut
variable {Ω : List Bits} {ids : List Nat} {ns : Noise} {gap : Int}

def charge (Ω : List Bits) (ns : Noise) (o : Wire) (p : List Op) (s : Env) :=
  joint Ω ns (fun x y => (gd o p (s x) (s y) : Int))

theorem charge_cons (Ω : List Bits) (ns : Noise) (o : Wire) (g : Op) (p : List Op) (s : Env) :
    charge Ω ns o (g::p) s =
      (wt o g p : Int)*cost Ω ns (fun x => out g (s x)) +
      charge Ω ns o p (fun x => step g (s x)) := by
  unfold charge cost joint
  simp only [gd,Int.natCast_add,Int.natCast_mul,sa,sl]

theorem fixed_advice (h : Spectrum Ω ids ns gap) (six : Six Ω ids) (nd : ids.Nodup)
    (pos : 0 < mass Ω) (ne : ids ≠ []) (o : Wire) (p : List Op) (s : Env) (i : Nat)
    (prev : Guesses) (valid : ∀ j, (prev j).src ∈ ids) :
    ∃ w : Guesses, (∀ j, (w j).src ∈ ids) ∧ (∀ j, j < i → w j = prev j) ∧
      2*gap*(total Ω (fun x => errors o w x p i s) : Int) ≤
        13*(3*mass Ω*mass ns*(count o p : Int) - 4*charge Ω ns o p s) := by
  induction p generalizing s i prev with
  | nil =>
    refine ⟨prev,valid,fun _ _ => rfl,?_⟩
    simp [total_cast,errors,count,charge,joint,gd,konst]
  | cons g p ih =>
    obtain ⟨u,hu,price⟩ := local_repair h six nd pos ne (fun x => out g (s x))
    let next : Guesses := fun j => if j = i then u else prev j
    have ok (j) : (next j).src ∈ ids := by unfold next; split; exact hu; exact valid j
    obtain ⟨w,hw,pref,tail⟩ := ih (fun x => step g (s x)) (i+1) next ok
    refine ⟨w,hw,fun j hj => (pref j (by omega)).trans (if_neg (by omega : j ≠ i)),?_⟩
    have eq : w i = u := (pref i (by omega)).trans (if_pos rfl)
    have e (x : Bits) : err x (link w i g s) = diff (out g (s x)) (u.read x) := by
      rw [link,err,eq]
      have v : step g (s x) g.dst = out g (s x) := by
        change write (s x) g.dst (out g (s x)) g.dst = _
        simp [write]
      simp only [v]
      change (if u.read x = out g (s x) then 0 else 1) = _
      cases u.read x <;> cases out g (s x) <;> decide
    rw [charge_cons,count,total_cast,Int.natCast_add]
    rw [total_cast] at tail
    simp only [errors,e,Int.natCast_add,Int.natCast_mul,sa,sl]
    have up := Int.mul_le_mul_of_nonneg_left price (show (0:Int) ≤ wt o g p by omega)
    unfold mistakes wt at up
    unfold wt
    grind

theorem raw_bound (h : Spectrum Ω ids ns gap) (six : Six Ω ids) (nd : ids.Nodup)
    (pos : 0 < mass Ω) (ne : ids ≠ []) (r : List Nat) :
    4*joint Ω ns (fun x y => (dist r x y : Int)) ≤ 3*mass Ω*mass ns*mass r := by
  rw [weighted_inputs,← sl]
  have a := sle r (f := fun i => 4*cost Ω ns (raw i)) (g := fun _ => 3*mass Ω*mass ns)
    (by
      intro i _
      obtain ⟨w,_,e⟩ := local_repair h six nd pos ne (raw i)
      have u : 0 ≤ mistakes Ω (raw i) w := nn _ (fun _ _ => by omega)
      have v := Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int) ≤ 2) (Int.le_of_lt h.gap_pos)) u
      dsimp only
      omega)
  rw [konst,Int.mul_comm (mass r)] at a
  exact a

theorem balanced_cost (h : Spectrum Ω ids ns gap) :
    4*joint Ω ns (fun x y => (dist ids x y : Int)) = 3*mass Ω*mass ns*mass ids := by
  rw [weighted_inputs,← sl,seq ids (g := fun _ => 3*mass Ω*mass ns)
    (fun i hi => input_cost h i hi),konst,Int.mul_comm (mass ids)]
end Audit.Spec
