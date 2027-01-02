import MCSPAudit.CodePower
namespace Audit.C8

/-- Finite numerical tail of the tower. P counts all rational points,
one more than the evaluation length. -/
structure Tower (P g : Nat → Nat) (d₀ : Nat) : Prop where
  start : ∀ i, 101 ≤ P i
  ratio : ∀ i, 101*g i ≤ 5*P i
  jump : ∀ i, P (i+1) ≤ d₀*P i
  unbounded : ∀ k, ∃ i, k ≤ P i

/-- Binary conclusion of Randriambololona, Proposition 15 at q=2, s=4.
The interface uses actual binary spaces and a list of distinct words.
The curve producing the instance is external. -/
def Proposition15 (P g : Nat → Nat) :=
  ∀ i a, g i ≤ a → 17*a < P i - 1 →
    ∃ (β : Type) (B : Grid β) (C : Vec β → Prop),
      B.pts.length = 45*(P i - 1) ∧ Space C ∧ Dim C (9*(a+1-g i)) ∧
      Apart B.pts C (P i - 1 - 17*a)

def LinearLength (K M : Nat) :=
  ∀ n : Nat, 1 ≤ n → ∃ (β : Type) (B : Grid β) (E : Code (Fin n) β) (d : Nat),
    n ≤ B.pts.length ∧ B.pts.length ≤ K*n ∧ 0 < d ∧ d ≤ B.pts.length ∧
    B.pts.length ≤ M*d ∧ Apart B.pts (image E) d

theorem field_constants :
    101*23 < 5*465 ∧ 17*23 < 465 ∧ 2*15*31 = 2*465 ∧ 15+31 = 2*23 := by decide

theorem estimates (p g n : Nat) (start : 101 ≤ p) (ratio : 101*g ≤ 5*p)
    (atleast : 20*n ≤ p-1) :
    let a := (p-1)/18
    let d := p-1-17*a
    g ≤ a ∧ 17*a < p-1 ∧ n ≤ 9*(a+1-g) ∧
    n ≤ 45*(p-1) ∧ 0 < d ∧ d ≤ 45*(p-1) ∧ 45*(p-1) ≤ 810*d := by
  dsimp only
  omega

theorem first_level {P g d₀} (t : Tower P g d₀) (n : Nat) (pos : 1 ≤ n) :
    ∃ i, 20*n ≤ P i-1 ∧ P i-1 ≤ (P 0+20*d₀)*n := by
  obtain ⟨i,big,least⟩ := Guards.minimum (t.unbounded (20*n+1))
  refine ⟨i,by omega,?_⟩
  cases i with
  | zero =>
    have k := Nat.mul_le_mul_left (P 0+20*d₀) pos
    rw [Nat.mul_one] at k; omega
  | succ i =>
    have small : P i ≤ 20*n := by
      apply Nat.le_of_not_gt; intro e
      have := least i e; omega
    have k := Nat.le_trans (t.jump i) (Nat.mul_le_mul_left d₀ small)
    rw [Nat.mul_left_comm,← Nat.mul_assoc] at k
    rw [Nat.add_mul]; omega

theorem base_family {P g d₀} (t : Tower P g d₀) (ag : Proposition15 P g) :
    LinearLength (45*(P 0+20*d₀)) 810 := by
  intro n pos
  obtain ⟨i,lo,hi⟩ := first_level t n pos
  obtain ⟨a,b,c,e,f,k,q⟩ := estimates _ _ _ (t.start i) (t.ratio i) lo
  obtain ⟨β,B,C,l,sp,dim,dist⟩ := ag i _ a b
  have smaller : Dim C n := by
    obtain ⟨ws,nd,sub,h⟩ := dim
    exact ⟨ws,nd,sub,Nat.le_trans (Nat.pow_le_pow_right (by decide) c) h⟩
  obtain ⟨E,u⟩ := systematic sp smaller
  refine ⟨β,B,E,_,l.symm ▸ e,?_,f,l.symm ▸ k,l.symm ▸ q,apart_sub dist ?_⟩
  · rw [l,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hi
  · rintro _ ⟨x,rfl⟩; exact u x
end Audit.C8
