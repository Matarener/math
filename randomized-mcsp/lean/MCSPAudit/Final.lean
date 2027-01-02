import MCSPAudit.Routing
import MCSPAudit.Hits
import MCSPAudit.Linearize

namespace Audit.XorBound
theorem cancellations (D Dw t e groups : Nat)
    (wires : Dw + D = 2*e + t) (free : D ≤ groups + e + t) :
    D ≤ Dw + t + 2*groups := by omega

/-- Counts may share a positive denominator. z is the radius loss 2N/(r+1).
E16 denotes sixteen times the expected weighted change. -/
theorem branching (s N k J E16 z : Int)
    (lower : 12*(N-k-z) ≤ E16)
    (upper : E16 ≤ 12*(s-N+k)-3*J) :
    J ≤ 4*(s-2*N)+8*k+4*z := by omega

theorem edges (s N k J u one m high : Int)
    (vertices : u ≤ J + k) (units : one ≤ u)
    (degree : one + 2*m + 3*high ≤ s + k - J)
    (partition : N = one + m + high) :
    N ≤ m + (s-2*N) + 3*k + J := by omega

/-- Replace F by a nonnegative integral upper bound. Counts may be scaled.
Here D is signed. The graph estimate is deliberately an explicit input. -/
theorem graph (F N D k J m u : Int) (positive : 0 ≤ F)
    (vertices : u ≤ J+k) (edgesLower : N ≤ m + D + 3*k + J)
    (girth : m ≤ F*u) :
    N ≤ D + (3+F)*k + (1+F)*J := by
  have := Int.mul_le_mul_of_nonneg_left vertices positive
  grind

theorem eliminate (F N D k J z : Int) (positive : 0 ≤ F)
    (ports : 0 ≤ k) (radius : 0 ≤ z)
    (branch : J ≤ 4*D + 8*k + 4*z)
    (density : N ≤ D + (3+F)*k + (1+F)*J) :
    4*N ≤ (5+4*F)*(4*D+9*k+4*z) := by
  have := Int.mul_le_mul_of_nonneg_left branch positive
  grind

/-- A denominator-cleared finite implication. All quantities are scaled
uniformly, except the coefficients. T is four times the gain. -/
theorem combine (N S a s k unit budget T : Nat)
    (ands : 7*a + 16*N ≤ 8*(S + budget))
    (linear : 8*N + T ≤ 4*s + 9*k)
    (expense : s+a ≤ S) (ports : k ≤ 2*a+unit) :
    280*N + 7*T ≤ 140*S + 112*budget + 63*unit := by omega
end Audit.XorBound

namespace Audit
open Guards Program
/-- Conditional end-to-end interface. The witness and the local acceptance
dictionary refer to the same program. G is a lower bound for four times
the XOR gain, multiplied by the number of sample points. -/
theorem finiteReduction (Ω A : List Bits) (ids : List Nat)
    (o : Wire) (prog : List Op) (short : Bits → Prop) (d : Bits)
    (f : Bits → Forest) (fs : Slots) (u : Bits → Nat) (zs : List Pair)
    (L : Bits → Bits → Nat) (N p b H original τ G : Nat)
    (pos : 0 < Ω.length) (hu : Uniform Ω) (sub : Ω ⊆ A)
    (correct : Local A ids (fun x => run o prog x = true))
    (cap : A.length ≤ 2^b) (nd : ids.Nodup) (size : N ≤ ids.length + p)
    (glue : ∀ x ∈ Ω, ∀ y, (∀ part ∈ f x, part.holds x y) → run o prog y = true)
    (physical : ∀ x ∈ Ω, Forest.cost (f x) + ands prog ≤ prog.length)
    (count : fs.length ≤ ands prog) (rich : ∀ z ∈ fs, Rich Ω (before none z))
    (route : ∀ x ∈ Ω, ∃ ls, ls.Perm fs ∧ Fits x (receipts x (f x)) ls)
    (repair : RepairData Ω f u H zs.length original)
    (hi : ∀ z ∈ zs, Independent Ω [z.1,z.2])
    (losses : 2*pairSum Ω L ≤ Ω.length*(Ω.length*τ))
    (spoil : ∀ x ∈ Ω, ∀ y ∈ Ω, tests zs x y ≤ L x y + 2*u x + 2*u y)
    (witness : ∀ v, short v → ∃ x, run o prog (add x v) ≠ run o prog x)
    (xorLemma : (∀ v, short v → ¬ Kernel o prog v) →
      8*(Ω.length*N) + G ≤ 4*(Ω.length*xors prog) + 9*(Ω.length*(ports o prog d).length)) :
    280*(Ω.length*N) + 7*G ≤ 140*(Ω.length*prog.length) +
      112*(2*(Ω.length*p + Ω.length*b) + 3*Ω.length + 25*(Ω.length*H) +
      44*(Ω.length*τ) + 423*total Ω u) + 63*Ω.length := by
  have hits := hits_bound hu pos zs hi L u τ losses spoil
  have bound := routedSix Ω A ids (fun x => run o prog x = true) f fs u
    N (ands prog) prog.length p b H zs.length original τ hu sub correct cap nd size
    glue physical count rich route repair hits
  have lin := xorLemma (distance o prog short witness)
  obtain ⟨hk,hs⟩ := costs o prog d
  apply XorBound.combine _ _ (Ω.length*ands prog) (Ω.length*xors prog)
    (Ω.length*(ports o prog d).length) _ _ _ _ lin
  · rw [← Nat.mul_add, hs]; exact Nat.le_refl _
  · rw [hk,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm Ω.length 2]; exact Nat.le_refl _
  · omega
end Audit
