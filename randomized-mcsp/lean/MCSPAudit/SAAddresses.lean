import MCSPAudit.SABoundary
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

def rows (n : Nat) := List.range (2^n)
def bit (n j : Nat) : Bits := fun i => decide (i < 2^n) && i.testBit j
def rawInputs (n : Nat) := (List.range n).map (bit n)

theorem bits_exist (n : Nat) (f : Nat → Bool) :
    ∃ i : Nat, i < 2^n ∧ ∀ j < n, i.testBit j = f j := by
  induction n generalizing f with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨i,h,e⟩ := ih (fun j => f (j+1))
    refine ⟨2*i+(f 0).toNat,?_,?_⟩
    · rw [Nat.pow_succ]; cases f 0 <;> simp <;> omega
    intro j hj
    cases j with
    | zero => rw [Nat.testBit_zero]; cases f 0 <;> simp <;> omega
    | succ j =>
      rw [Nat.testBit_succ,show (2*i+(f 0).toNat)/2 = i from by cases f 0 <;> simp <;> omega]
      exact e j (by omega)

theorem canonical (n : Nat) : Addresses (rows n) (rawInputs n) := by
  refine ⟨List.nodup_range,?_,?_⟩
  · intro z
    obtain ⟨i,h,e⟩ := bits_exist n (fun j => z (bit n j))
    refine ⟨i,List.mem_range.mpr h,?_⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have a := e j (List.mem_range.mp hj)
    simpa only [bit,h,decide_true,Bool.true_and] using a.symm
  intro i hi j hj e
  have a := List.mem_range.mp hi
  have b := List.mem_range.mp hj
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases t : k < n
  · simpa [bit,a,b] using e (bit n k) (List.mem_map.mpr ⟨k,List.mem_range.mpr t,rfl⟩)
  have l : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a l),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b l)]

theorem lengths (n : Nat) : (rows n).length = 2^n ∧ (rawInputs n).length = n := by
  simp [rows,rawInputs]

end Audit.Sampling
