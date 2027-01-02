import MCSPAudit.XGeneral
namespace Audit.X7
open Program Packing Repair Cut
open Spec (projects)
open Spec.Test (Column Data)

theorem budget (D L : Int) (pd : 0 < D) (d : D ≤ L) (P b h T t : Nat)
    (tiny : P+(b+1) ≤ t+1) (cuts : h ≤ t+1) (loss : T ≤ 3*(t+1)) :
    D*(20*(t:Int)+9) + 16*cost D L P (b+1) h T ≤ 299636*L*((t:Int)+1) := by
  have p := Int.le_of_lt pd
  have a := Int.mul_le_mul_of_nonneg_left
    (show 2*((P:Int)+((b+1:Nat):Int))+3+25*h+44*T ≤ 162*((t:Int)+1) by omega) p
  have z := Int.mul_le_mul_of_nonneg_left (show 20*(t:Int)+9 ≤ 20*((t:Int)+1) by omega) p
  have x := Int.mul_le_mul_of_nonneg_right d (show 0 ≤ (t:Int)+1 by omega)
  have y := Int.mul_le_mul_of_nonneg_left (show (T:Int) ≤ 3*((t:Int)+1) by omega)
    (show 0 ≤ L by omega)
  unfold cost
  grind

theorem margin (Y W D L N q fee : Int) (pos : 0 < Y) (pd : 0 < D) (pn : 0 < N)
    (radius : 4*Y ≤ W) (fraction : 160000*Y*L*q ≤ D*N)
    (payment : fee ≤ 299636*L*q) :
    Y*(W*fee+8*D*N) < 4*D*W*N := by
  have w : 0 < W := by omega
  have a := Int.mul_le_mul_of_nonneg_left payment (Int.le_of_lt pos)
  have h : Y*fee < 2*D*N := by
    have := Int.mul_pos pd pn
    grind
  have b := Int.mul_lt_mul_of_pos_left h w
  have c := Int.mul_le_mul_of_nonneg_right radius (Int.le_of_lt (Int.mul_pos pd pn))
  grind

/-- A conservative sufficient condition with no circuit-dependent costs. -/
theorem sufficient {N P b R B r F t h u : Nat} {D L : Int}
    (pn : 0 < N) (pd : 0 < D) (d : D ≤ L)
    (cl : 2*N+t < B*(h+1)) (sq : 2*(2*N+t)*b < (u+1)*(u+1))
    (small : P+(b+1) ≤ t+1) (cuts : h ≤ t+1) (loss : K N P R b u ≤ t+1)
    (radius : 4*(5+4*F) ≤ r+1)
    (target : 160000*(5+4*(F:Int))*L*((t:Int)+1) ≤ D*N) :
    Threshold N P b R B r F t h u D L := by
  refine ⟨cl,sq,?_⟩
  exact margin _ _ _ _ _ _ _ (by omega) pd (by omega) (by omega) target
    (budget D L pd d P b h _ t small cuts (by omega))

theorem additive_gain {Ω A : List Bits} {ids P : Row} {js : List Column} {D : Int}
    {o : Wire} {p : List Op} {R b B r F j q h u : Nat}
    (s : Sample Ω A o p ids P R b) (d : Data Ω ids js D)
    (ne : ids ≠ []) (big : 3 ≤ B) (pr : projects Ω ids (2*B+1))
    (rad : 2 ≤ R)
    (ok : ∀ w : Guesses, (∀ i, (w i).src ∈ ids) →
      (prepared o p (advice w) B).flatMap addresses ⊆ ids)
    (witness : ∀ v, Short ids r v → ∃ x, run o p (add x v) ≠ run o p x)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (power : ids.length < F^j) (pos : 1 ≤ F)
    (cl : 2*ids.length+q ≤ B*(h+1)) (sq : 2*(2*ids.length+q)*b < (u+1)*(u+1))
    (small : P.length+b+1 ≤ q) (cuts : h ≤ q) (loss : K ids.length P.length R b u ≤ q)
    (radius : 4*(5+4*F) ≤ r+1)
    (target : 160000*(5+4*(F:Int))*Spec.mass js*q ≤ D*ids.length) :
    2*ids.length+q ≤ p.length := by
  have pn : 0 < ids.length := Nat.pos_of_ne_zero (fun e => ne (List.eq_nil_of_length_eq_zero e))
  have cond : Threshold ids.length P.length b R B r F (q-1) h u D (Spec.mass js) := by
    apply sufficient pn d.pos d.le (by omega) _ (by omega) (by omega) (by omega) radius
    · rwa [show ((q-1:Nat):Int)+1 = (q:Int) by omega]
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) sq
  have := above_two s d ne big pr rad ok witness hr le power pos cond
  omega
end Audit.X7
