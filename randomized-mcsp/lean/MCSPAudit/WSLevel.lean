import MCSPAudit.WSKummer
namespace Audit.C8.WS
open RR Inner F512 Classical
variable {β R : Type}

theorem distinct (r s k j : Nat) (lt : r < s) (b : s < 511) :
    weight r + 511*k ≠ weight s + 511*j := by
  have t := (clears r).2
  have u := (clears s).2
  unfold weight
  intro e
  have eq : (s:Int) - r = 511 *
      (66*(8*(clearB r:Int)+(k:Int)-8*(clearB s:Int)-(j:Int)) + 31*((s:Int)-r)) := by
    omega
  omega

def witnesses (a : Nat) := rows weight a 511 511
theorem witness_nd (a) : (witnesses a).Nodup :=
  rows_nd (by decide) distinct

theorem count_bound {A : Pointed β R} {V : Type} (C : Chart A V) (a) :
    total weight a 511 511 ≤ a+1-gaps A a := by
  rw [← rows_length]
  apply below A (witness_nd _)
  intro x h
  obtain ⟨p,r,_,k,rfl⟩ := (rows_mem (by decide : 0 < 511)).mp h
  exact ⟨p,orders C r k⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem first_count : total weight 6471 511 511 = 1405 := by decide +kernel

theorem first_parameters :
    511*256 = 130816 ∧ 14*130816/283 = 6471 ∧
    130816-17*6471 = 20809 ∧ 45*130816 ≤ 283*20809 := by decide

theorem first_bound {A : Pointed β R} {V : Type} (C : Chart A V) :
    12645 ≤ 9*(6471+1-gaps A 6471) := by
  have b := count_bound C 6471
  rw [first_count] at b
  exact Nat.mul_le_mul_left 9 b

theorem first_code {A : Pointed β R} {V : Type} (C : Chart A V)
    (B : Grid β) (size : B.pts.length = 130816) :
    ∃ (δ : Type) (T : Grid δ) (E : Code (Fin 12645) δ),
      T.pts.length = 5886720 ∧ Apart T.pts (image E) 20809 := by
  obtain ⟨δ,T,E,l,d⟩ := one_degree A B (by rw [size]; decide) (first_bound C)
  rw [size] at l d
  exact ⟨δ,T,E,l,d⟩

end Audit.C8.WS
