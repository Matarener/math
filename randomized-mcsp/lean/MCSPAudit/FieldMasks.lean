import MCSPAudit.CodePair
namespace Audit.C8.F512
open Inner

/-- Column i of the truth table on n bits, least significant bit first. -/
def mask : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i =>
    let w := 2^n
    if i = n then (2^w-1) <<< w else
      let u := mask n i % (2^w)
      u ||| (u <<< w)

theorem mask_bit {n i k : Nat} (hi : i < n) (hk : k < 2^n) :
    (mask n i).testBit k = k.testBit i := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [Nat.two_pow_succ] at hk
    rw [mask]
    dsimp only
    split
    next e =>
      subst i
      rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      by_cases h : k < 2^n
      · simp [Nat.testBit_lt_two_pow h, Nat.not_le.mpr h]
      · have e : k = 2^n + (k-2^n) := by omega
        have t := Nat.testBit_two_pow_add_eq (k-2^n) n
        rw [← e, Nat.testBit_lt_two_pow (by omega : k-2^n < 2^n)] at t
        simp [t,show k-2^n < 2^n by omega,show k ≥ 2^n by omega]
    next ne =>
      have lt : i < n := by omega
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
      by_cases h : k < 2^n
      · simp [h,Nat.not_le.mpr h,ih lt h]
      · have e : k = 2^n + (k-2^n) := by omega
        have t := Nat.testBit_two_pow_add_gt lt (k-2^n)
        rw [← e] at t
        have p : k-2^n < 2^n := by omega
        simp [h,p,show k ≥ 2^n by omega,ih lt p,t]

theorem address (n : Nat) (v : Nat → Bool) :
    ∃ k, k < 2^n ∧ ∀ i, i < n → k.testBit i = v i := by
  induction n with
  | zero => exact ⟨0,by decide,by intros; omega⟩
  | succ n ih =>
    obtain ⟨k,h,e⟩ := ih
    rw [Nat.two_pow_succ]
    cases z : v n with
    | false =>
      refine ⟨k,by omega,?_⟩
      intro i hi
      by_cases a : i = n
      · subst i; rw [Nat.testBit_lt_two_pow h,z]
      · exact e i (by omega)
    | true =>
      refine ⟨2^n+k,by omega,?_⟩
      intro i hi
      by_cases a : i = n
      · subst i; rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow h,z]; rfl
      · rw [Nat.testBit_two_pow_add_gt (by omega : i < n),e i (by omega)]

abbrev Planes (n : Nat) := Fin n → Nat
abbrev Nine := Planes 9
abbrev Wide := Planes 45
def atBit {n} (k : Nat) (v : Planes n) : Vec (Fin n) := fun i => (v i).testBit k
def X : Nine := fun i => mask 18 i.val
def Y : Nine := fun i => mask 18 (9+i.val)

theorem covers (x y : Symbol) :
    ∃ k, k < 262144 ∧ atBit k X = x ∧ atBit k Y = y := by
  let v := fun i : Nat => if h : i < 9 then x ⟨i,h⟩ else y ⟨(i-9)%9,by omega⟩
  obtain ⟨k,h,e⟩ := address 18 v
  refine ⟨k,h,?_,?_⟩
  · funext i
    unfold atBit X
    rw [mask_bit (by omega) h,e _ (by omega)]
    simp [v,i.isLt]
  · funext i
    unfold atBit Y
    rw [mask_bit (by omega) h,e _ (by omega)]
    simp [v,Nat.mod_eq_of_lt i.isLt,show ¬9+i.val < 9 by omega]
end Audit.C8.F512
