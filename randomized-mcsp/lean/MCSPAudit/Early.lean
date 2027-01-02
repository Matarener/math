import Std
/-! Local packing and double-counting steps, followed by integer-scaled
moment and coupling estimates. No real-valued axioms are used. -/
namespace Audit.Early

theorem normalize (f : Bool → Bool → Bool) (lo : f false false = false)
    (hi : f true true = true) :
    f = (· && ·) ∨ f = (· || ·) ∨ f = (fun x _ => x) ∨ f = (fun _ y => y) := by
  cases a : f true false <;> cases b : f false true
  · left; funext x y; cases x <;> cases y <;> assumption
  · right; right; right; funext x y; cases x <;> cases y <;> assumption
  · right; right; left; funext x y; cases x <;> cases y <;> assumption
  · right; left; funext x y; cases x <;> cases y <;> assumption

abbrev Moves := List (Bool × Bool)
def separated (xs : Moves) := xs.countP Prod.fst ≤ 1 ∧ xs.countP Prod.snd ≤ 1
def both (z : Bool × Bool) := z.1 && z.2
def either (z : Bool × Bool) := z.1 || z.2

theorem capacities (xs : Moves) :
    xs.countP both ≤ xs.countP Prod.fst ∧
    xs.countP either ≤ xs.countP Prod.fst + xs.countP Prod.snd := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    rcases z with ⟨a,b⟩
    cases a <;> cases b <;> simp [both,either] at * <;> omega

/-- AND uses (zero, one), OR uses (one, zero). The excess counts
over the one permitted move at each corner add to at most one. -/
theorem restore (xs ys : Moves) (a : separated xs) (b : separated ys) :
    (xs.countP both - 1) + (ys.countP either - 1) ≤ 1 := by
  have := capacities xs
  have := capacities ys
  unfold separated at *
  omega

theorem baseSlots (D e m d0 d1 : Nat)
    (slots : m + 2*D ≤ 2*m + 2*e + 2*d0 + d1) :
    2*D ≤ 2*e + m + (2*d0+d1) := by omega

theorem changes (D e m copy L Dw K : Nat)
    (wires : D + m + copy + Dw = 2*m + 2*e + copy + L)
    (packing : 2*D ≤ 2*e + m + K) :
    Dw + K ≥ D + L := by omega

theorem pairSign (N W D Dw L K τ : Int)
    (pair : Dw + K ≥ D + L) (slack : τ = W - N + 2*K) :
    W - 2*Dw ≤ N - 2*D + τ - 2*L := by omega

/-- All terms are in the same units. G is the independent correlation
sum, B the second correlation sum, E the gamma-weighted residual. -/
theorem couplings (W N K τ G L B E : Int)
    (slack : τ = W-N+2*K) (kn : 0 ≤ K) (ln : 0 ≤ L)
    (square : 0 ≤ G) (first : G ≤ τ-2*L)
    (second : 2*B ≤ -N+2*τ) (gap : -W+2*E ≤ 2*B) :
    0 ≤ τ ∧ 2*L ≤ τ ∧ 2*E ≤ 3*τ := by omega

/-- d, eta and c² are scaled by q². M is scaled by q⁴.
The two moment estimates remain hypotheses. -/
theorem rounding (q c d eta M : Nat)
    (residual : d + eta = q*q) (maxSq : c*c ≤ d)
    (fourth : 2*d*(d-c*c) ≤ M)
    (cs : M*M ≤ (12*eta*(q*q))*M) :
    q*q ≤ q*c + 13*eta := by
  have hm : M ≤ 12*eta*(q*q) := by
    by_cases h : 0 < M
    · exact Nat.le_of_mul_le_mul_right cs h
    · omega
  by_cases half : q*q ≤ 2*d
  · have mul := Nat.mul_le_mul_right (d-c*c) half
    rw [Nat.mul_comm (q*q) (d-c*c)] at mul
    have bound : d-c*c ≤ 12*eta := by
      by_cases h : 0 < q*q
      · apply Nat.le_of_mul_le_mul_right _ h
        exact Nat.le_trans mul (Nat.le_trans fourth hm)
      · omega
    have le : c ≤ q := by
      apply Nat.le_of_not_gt
      intro gt
      have := Nat.mul_le_mul (show q+1 ≤ c by omega) (show q+1 ≤ c by omega)
      rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at this
      omega
    have := Nat.mul_le_mul_right c le
    omega
  · omega

theorem weighted (γ E U τ : Nat)
    (gap : 2*(γ*E) ≤ 3*τ) (errors : 2*U ≤ 13*E) :
    4*(γ*U) ≤ 39*τ := by
  have h := Nat.mul_le_mul_left γ errors
  rw [Nat.mul_left_comm γ 2, Nat.mul_left_comm γ 13] at h
  omega
end Audit.Early
