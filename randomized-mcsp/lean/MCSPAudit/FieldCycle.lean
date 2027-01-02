import MCSPAudit.FieldLaws
namespace Audit.C8.F512
open Inner

def bits (n : Nat) : Symbol := fun i => n.testBit i.val

theorem full_bits (x : Symbol) : ∃ n, n < 512 ∧ bits n = x := by
  obtain ⟨n,h,e⟩ := address 9 (fun i => if h : i < 9 then x ⟨i,h⟩ else false)
  exact ⟨n,h,funext fun i => by simpa [bits,i.isLt] using e i.val i.isLt⟩

theorem bits_inj (i j : Fin 512) (eq : bits i.val = bits j.val) : i = j := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h : k < 9
  · exact congrFun eq ⟨k,h⟩
  have p : 512 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ k by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le i.isLt p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le j.isLt p)]

set_option maxRecDepth 4096 in
theorem cardinal : ∃ B : Grid Symbol, B.pts.length = 512 := by
  let f := fun i : Fin 512 => bits i.val
  refine ⟨⟨(finGrid 512).pts.map f,?_,map_nd (finGrid 512).nd f bits_inj⟩,?_⟩
  · intro x
    obtain ⟨i,h,rfl⟩ := full_bits x
    exact List.mem_map.mpr ⟨⟨i,h⟩,(finGrid 512).full _,rfl⟩
  · rw [List.length_map]; exact List.length_finRange

/-- T-shift in a packed polynomial. 17 is the feedback polynomial 1+T^4. -/
def shift (n : Nat) := ((n <<< 1) &&& 511) ^^^ (if n.testBit 8 then 17 else 0)

theorem bits_shift (n : Nat) : bits (shift n) = xt (bits n) := by
  have m : ∀ i : Fin 9, Nat.testBit 511 i.val = true := by decide
  have f : ∀ i : Fin 9, Nat.testBit 17 i.val = decide (i.val = 0 ∨ i.val = 4) := by decide
  funext i
  simp only [bits,shift,xt,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,m,
    Bool.and_true]
  cases z : n.testBit 8 <;> by_cases h : i.val = 0 <;> by_cases a : i.val = 4 <;>
    simp [h,a,f,show i.val ≥ 1 ↔ i.val ≠ 0 by omega] <;>
    simp only [show (8 : Fin 9).val = 8 from rfl, show (3 : Fin 9).val = 3 from rfl,
      show Nat.testBit 17 4 = true by decide,z,Bool.xor_false]

def word : Nat → Nat
  | 0 => 1
  | n+1 => shift (word n)

def marked : Nat → Nat
  | 0 => 0
  | n+1 => marked n ||| 2^(word n)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem cycle : word 511 = 1 ∧ (marked 511 ||| 1) = 2^512-1 := by decide +kernel

theorem marked_mem {i : Nat} (n : Nat) (h : (marked n).testBit i = true) :
    ∃ k, k < n ∧ word k = i := by
  induction n with
  | zero => simp [marked] at h
  | succ n ih =>
    rw [marked,Nat.testBit_or,Nat.testBit_two_pow] at h
    rcases Bool.or_eq_true_iff.mp h with a|a
    · obtain ⟨k,hk,e⟩ := ih a; exact ⟨k,by omega,e⟩
    · exact ⟨n,by omega,of_decide_eq_true a⟩

set_option exponentiation.threshold 1024 in
theorem primitive (x : Symbol) (nz : x ≠ nilV) : ∃ k, k < 511 ∧ bits (word k) = x := by
  obtain ⟨i,h,rfl⟩ := full_bits x
  have pos : i ≠ 0 := by
    intro e; subst i; apply nz; funext j; simp [bits,nilV]
  have t : (marked 511 ||| 1).testBit i = true := by
    rw [cycle.2,Nat.testBit_two_pow_sub_one]; exact decide_eq_true h
  rw [Nat.testBit_or,show (1:Nat) = 2^0 from rfl,Nat.testBit_two_pow] at t
  obtain ⟨k,hk,r⟩ := marked_mem 511 (i := i) (by simpa [Ne.symm pos] using t)
  exact ⟨k,hk,congrArg bits r⟩

theorem word_mul (n m : Nat) :
    mul (bits (word n)) (bits (word m)) = bits (word (n+m)) := by
  induction n with
  | zero =>
    rw [Nat.zero_add,comm,word]
    have e : bits 1 = one := funext (show ∀ i : Fin 9, bits 1 i = one i by decide)
    rw [e,mul_one]
  | succ n ih =>
    rw [Nat.succ_add,word,word,bits_shift,bits_shift,xt_mul,ih]

theorem inverse (x : Symbol) (nz : x ≠ nilV) : ∃ y, mul x y = one := by
  obtain ⟨k,hk,rfl⟩ := primitive x nz
  refine ⟨bits (word (511-k)),?_⟩
  rw [word_mul,show k+(511-k) = 511 by omega,cycle.1]
  exact funext (show ∀ i : Fin 9, bits 1 i = one i by decide)
end Audit.C8.F512
