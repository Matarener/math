import MCSPAudit.XProgram
namespace Audit.X7
open Program Packing
open Spec (mass)
open Spec.Test (Linear)

/-- Four times the Section 7 inequality, with both denominators cleared.
The integer F may be any positive integer with N < F^j. -/
def Bound (N s k r F : Nat) :=
  8*((r:Int)+1)*N*(5+4*(F:Int)) + 4*((r:Int)+1)*N ≤
  (5+4*(F:Int))*(((r:Int)+1)*(4*(s:Int)+9*(k:Int))+8*N)

theorem arithmetic (N s k J R F : Int) (pn : 0 ≤ N) (pk : 0 ≤ k)
    (pr : 0 ≤ R) (pf : 0 ≤ F)
    (h : R*J ≤ 4*(R*(s-2*N))+8*(R*k)+8*N)
    (d : 3*N ≤ s+(3+F)*k+(1+F)*J) :
    8*R*N*(5+4*F)+4*R*N ≤ (5+4*F)*(R*(4*s+9*k)+8*N) := by
  have u : R*N ≤ R*(s-2*N)+(3+F)*(R*k)+(1+F)*(R*J) := by
    have := Int.mul_le_mul_of_nonneg_left d pr
    grind
  have t := XorBound.eliminate F (R*N) (R*(s-2*N)) (R*k) (R*J) (2*N)
    pf (Int.mul_nonneg pr pk) (by omega) (by omega) u
  grind

theorem xor_lemma {ids : Row} {fs : Forms} {s r F j : Nat}
    (nd : ids.Nodup) (code : Can (Heavy ids) (Base ids) s fs)
    (linear : ∀ f ∈ fs, Linear f) (far : Far ids r fs)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < F^j) (pos : 1 ≤ F) :
    Bound ids.length s fs.length r F := by
  obtain ⟨M,ex,l⟩ := layout code
  have a := branch l nd far linear
  have b := raw_density l nd far hr le big pos
  apply arithmetic (mass ids) s (mass fs) (mass ex) (r+1) F
    (by unfold mass; omega) (by unfold mass; omega) (by omega) (by omega) a
  have := Int.ofNat_le.mpr b
  simpa [mass] using this

theorem program_bound {ids : Row} {r F j : Nat} (o : Wire) (p : List Op)
    (nd : ids.Nodup)
    (witness : ∀ d, Short ids r d → ∃ x, run o p (add x d) ≠ run o p x)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < F^j) (pos : 1 ≤ F) :
    Bound ids.length (xors p) (2*ands p+1) r F := by
  obtain ⟨fs,h,l,e,far⟩ := realize ids nd o p r witness
  rw [← e]
  exact xor_lemma nd h l far hr le big pos
end Audit.X7
