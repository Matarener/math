import MCSPAudit.FieldCertificate
namespace Audit.C8.F512
open Inner

/-- The low-bit-first polynomial loop used by the independent checker.
0x211 represents T^9 + T^4 + 1. -/
def advance (a : Nat) : Nat :=
  let u := a <<< 1
  if u &&& 512 != 0 then u ^^^ 0x211 else u

def loop (a b : Nat) : Nat :=
  if b = 0 then 0 else
    (if b &&& 1 != 0 then a else 0) ^^^ loop (advance a) (b/2)
termination_by b
decreasing_by omega

set_option maxRecDepth 4096 in
theorem shift_table : ∀ i : Fin 512, advance i.val = shift i.val ∧ advance i.val < 512 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem split_table : ∀ i : Fin 512, ∀ j : Fin 9,
    bits i.val j = add (scale (i.val &&& 1 != 0) one) (xt (bits (i.val/2))) j := by
  decide +kernel

theorem loop_ok (a b : Nat) (ha : a < 512) (hb : b < 512) :
    bits (loop a b) = mul (bits a) (bits b) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    rw [loop]
    split
    next z =>
      subst b
      have q : bits 0 = nilV := by funext i; simp [bits,nilV]
      rw [q,comm,zero_mul]
    next ne =>
      obtain ⟨e,h⟩ := shift_table ⟨a,ha⟩
      have k := ih (b/2) (by omega) (advance a) h (by omega)
      have u : bits (advance a) = xt (bits a) := by rw [show advance a = shift a from e,bits_shift]
      rw [u,xt_mul] at k
      have t : bits b = add (scale (b &&& 1 != 0) one) (xt (bits (b/2))) :=
        funext (split_table ⟨b,hb⟩)
      have z (r s : Nat) : bits (r ^^^ s) = add (bits r) (bits s) :=
        funext fun _ => Nat.testBit_xor _ _ _
      rw [z,k,t,comm (bits a) (add _ _),add_mul,scale_mul,xt_mul,comm one,mul_one,comm (bits (b/2))]
      have w : bits (if b &&& 1 != 0 then a else 0) = scale (b &&& 1 != 0) (bits a) := by
        cases p : (b &&& 1 != 0) <;> funext i <;> simp [scale,bits]
      rw [w]
theorem loop_bound (a b : Nat) (ha : a < 512) : loop a b < 512 := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    rw [loop]
    split
    · decide
    · apply Nat.xor_lt_two_pow (n := 9)
      · split
        · exact ha
        · decide
      · exact ih _ (by omega) _ (shift_table ⟨a,ha⟩).2

theorem loop_two (a : Nat) : loop a 2 = advance a := by
  rw [loop,show 2/2 = (1 : Nat) from rfl,loop,show 1/2 = (0 : Nat) from rfl,loop]
  simp

theorem loop_product (a b : Fin 512) :
    ∃ c : Fin 512, c.val = loop a.val b.val ∧ bits c.val = mul (bits a.val) (bits b.val) :=
  ⟨⟨_,loop_bound _ b.val a.isLt⟩,rfl,loop_ok _ _ a.isLt b.isLt⟩
end Audit.C8.F512
