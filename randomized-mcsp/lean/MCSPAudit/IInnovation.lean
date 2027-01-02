import MCSPAudit.IDouble
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

noncomputable def countNew (U : Domain) : Prog → Env → List Signal → Nat
  | [],_,_ => 0
  | .bin g::p,s,h => countNew U p (advance s (.bin g)) h
  | .ask q::p,s,h =>
    let f := signal s (.ask q)
    countNew U p (advance s (.ask q)) (f::h) + if Amb U h f then 1 else 0

theorem growth {U W B p s h P} (a : AllRank U W B p s) (pool : Pool U h B P) :
    P.length * 2^(countNew U p s h) ≤ 2^B.length := by
  induction p generalizing s h P with
  | nil =>
    have b := Col.incl pool.nd pool.sub
    rw [cube_size] at b
    simpa [countNew] using b
  | cons g p ih =>
    cases g with
    | bin g => exact ih a pool
    | ask q =>
      by_cases e : Amb U h (signal s (.ask q))
      · obtain ⟨Q,u,d⟩ := double pool e a.1.1
        have step := ih a.2 u
        rw [d,Nat.mul_assoc,Nat.mul_comm 2] at step
        simpa only [countNew,if_pos e,Nat.pow_succ] using step
      · simpa only [countNew,if_neg e,Nat.add_zero] using
          ih a.2 (pool.weaken (signal s (.ask q)))

theorem new_le_rank {U W B p s} (a : AllRank U W B p s) :
    countNew U p s [] ≤ B.length := by
  have start : Pool U [] B [fun _ => false] :=
    ⟨by simp,List.cons_subset.mpr ⟨cube_sub (List.nil_sublist _),by simp⟩,
      by simp⟩
  have le := growth a start
  simp at le
  exact Nat.le_of_not_gt (fun e => Nat.not_lt_of_ge le
    (Nat.pow_lt_pow_right (by decide : 1 < 2) e))

theorem traffic {U t W B p s h} (a : AllRank U W B p s) (tr : Tracks U t p s h) :
    width t p ≤ W * countNew U p s h := by
  induction p generalizing s h with
  | nil => simp [width]
  | cons g p ih =>
    cases g with
    | bin g => exact ih a tr
    | ask q =>
      have e := ih a.2 tr.2
      have l := a.1.2
      rw [width,tr.1,takePins,countNew]
      by_cases u : Amb U h (signal s (.ask q)) <;>
        simp only [u,if_true,if_false,List.length_nil,Nat.mul_add,Nat.mul_one,Nat.mul_zero] <;> omega

end Audit.IR
