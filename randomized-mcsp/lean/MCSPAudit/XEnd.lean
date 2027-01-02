import MCSPAudit.XBalls
namespace Audit.X7
open Program Packing Cut Repair
open Spec (projects Table basis)
open Spec.Test (Column SquareCode Word Generator draws move Linear certificate)

/-- Finite, two-sided, worst-case-per-input statement. The list of tests,
the fixed seed, the spectral estimate, the literal guesses and the XOR
inequality are all constructed in the proof. S bounds each realization. -/
theorem randomized_gain {Ω A : List Bits} {truth : Signal} {ids P : Row}
    {js : List Column} {D : Int} {o : Wire} {R b B r F j q h u m S : Nat}
    {C Sq : Word → Prop} {inputs : List Bits} {rest : Forms}
    (seeds : List (List Binary))
    (bound : ∀ c ∈ seeds, c.length ≤ S)
    (err : ∀ x, seeds.countP (fun c => original o c x != truth x) ≤ m)
    (small : budgetTests A.length ids.length R r * m < seeds.length)
    (nd : ids.Nodup) (ne : ids ≠ []) (sub : Ω ⊆ A) (cap : A.length < 2^(b+1))
    (dom : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i, x i ≠ y i → i ∈ ids)
    (yes : ∀ x ∈ A, truth x = true)
    (near : ShortLocal A ids P R (fun x => truth x = true))
    (change : ∀ v, Short ids r v → ∃ x, truth (add x v) ≠ truth x)
    (code : SquareCode ids js D C Sq) (gen : Generator Ω ids js inputs)
    (hu : Guards.Uniform Ω)
    (reach : ∀ a ∈ js, ∀ z ∈ draws, ∃ x ∈ Ω, move ids a z x ∈ Ω)
    (dp : 0 < D) (dl : D ≤ Spec.mass js) (tab : Table Ω (basis ids rest))
    (lin : ∀ f ∈ rest, Linear f)
    (big : 3 ≤ B) (pr : projects Ω ids (2*B+1)) (rad : 2 ≤ R)
    (ok : ∀ c ∈ seeds, ∀ w : Guesses, (∀ i, (w i).src ∈ ids) →
      (prepared o (core o c) (advice w) B).flatMap addresses ⊆ ids)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < F^j) (pos : 1 ≤ F)
    (cl : 2*ids.length+q ≤ B*(h+1)) (sq : 2*(2*ids.length+q)*b < (u+1)*(u+1))
    (tiny : P.length+b+1 ≤ q) (cuts : h ≤ q) (loss : K ids.length P.length R b u ≤ q)
    (radius : 4*(5+4*F) ≤ r+1)
    (target : 160000*(5+4*(F:Int))*Spec.mass js*q ≤ D*ids.length) :
    2*ids.length+q ≤ S := by
  obtain ⟨x,hx,_⟩ := pr [] (by simp) (by simp) zero
  have d := certificate code gen nd hu (List.length_pos_of_mem hx) reach dp dl tab lin
  have pn : 0 < ids.length := Nat.pos_of_ne_zero (fun e => ne (List.eq_nil_of_length_eq_zero e))
  have cond : Threshold ids.length P.length b R B r F (q-1) h u D (Spec.mass js) := by
    apply sufficient pn dp dl (by omega) _ (by omega) (by omega) (by omega) radius
    · rwa [show ((q-1:Nat):Int)+1 = (q:Int) by omega]
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) sq
  obtain ⟨tests,checks,len⟩ := test_cover nd ne yes near change
  have failure := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m len) small
  have := finite_randomized seeds bound (fun x _ => err x) failure checks
    nd ne sub cap dom d big pr rad ok hr le power pos cond
  omega
end Audit.X7
