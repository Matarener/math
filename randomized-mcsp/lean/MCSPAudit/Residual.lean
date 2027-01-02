import MCSPAudit.Moments
namespace Audit.Spec
open Packing

theorem proj (Ω : List Bits) (ids : List Nat) (f : Signal) :
    sm Ω (fun x => sign (f x)*lin ids (coef Ω f) x) = energy ids (coef Ω f) := by
  unfold lin energy
  simp only [← sl]
  rw [swap]
  apply seq
  intro i _
  conv => lhs; arg 2; ext x; rw [Int.mul_left_comm]
  rw [sl]
  change coef Ω f i * coef Ω f i = _
  grind

theorem energy_le {Ω ids} (h : Six Ω ids) (nd : ids.Nodup) (pos : 0 < mass Ω)
    (f : Signal) : energy ids (coef Ω f) ≤ mass Ω ^ 2 := by
  let a := coef Ω f
  let m := mass Ω
  have b := (moments h a ids (by exact List.Subset.refl _) nd).1
  have k : 0 ≤ sm Ω (fun x =>
      lin ids a x^2 - 2*m*(sign (f x)*lin ids a x) + m^2) := by
    apply nn
    intro x _
    have q := sq (lin ids a x - m*sign (f x))
    have e : lin ids a x^2 - 2*m*(sign (f x)*lin ids a x) + m^2 =
        (lin ids a x - m*sign (f x))^2 := by unfold sign; split <;> grind
    rwa [e]
  unfold mom at b
  unfold a at k b
  rw [sa,ss,konst,sl,proj,b] at k
  unfold m at k
  apply Int.le_of_mul_le_mul_left _ pos
  grind

theorem sos (m d t : Int) (b : Bool) :
    24*m^2*(t^4 - (m^2+d)*t^2 + m^2*d) ≤
      144*m^4*(t^2 - 2*m*(sign b*t) + m^2) +
      2*(t^6 + (m^2-2*d)*t^4 + (d^2-2*d*m^2)*t^2 + m^2*d^2) := by
  let u := 12*m^2*(t-m*sign b) - (t+m*sign b)*(t^2-d)
  let v := (t-m*sign b)*(t^2-d)
  have eq : 144*m^4*(t^2 - 2*m*(sign b*t) + m^2) +
      2*(t^6 + (m^2-2*d)*t^4 + (d^2-2*d*m^2)*t^2 + m^2*d^2) -
      24*m^2*(t^4 - (m^2+d)*t^2 + m^2*d) = u^2 + v^2 := by
    unfold u v sign; split <;> grind
  have := sq u
  have := sq v
  omega

theorem simplify_sos (m d v w : Int) (pos : 0 < m) (le : d ≤ m^2)
    (top : w ≤ m*(d^3+7*d*v))
    (h : 24*m^2*(m*(d^2+v) - (m^2+d)*(m*d) + m*(m^2*d)) ≤
      144*m^4*(m*d - 2*m*d + m*m^2) +
      2*(w + (m^2-2*d)*(m*(d^2+v)) + (d^2-2*d*m^2)*(m*d) + m*(m^2*d^2))) :
    v ≤ 12*m^2*(m^2-d) := by
  by_cases hv : 0 ≤ v
  · have a := Int.mul_le_mul_of_nonneg_right le (Int.mul_nonneg (Int.le_of_lt pos) hv)
    have pm := Int.mul_pos (Int.mul_pos pos pos) pos
    apply Int.le_of_mul_le_mul_left _ pm
    grind
  · have := Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int) ≤ 12) (sq m))
      (show 0 ≤ m^2-d by omega)
    omega

theorem small_variance {Ω ids} (h : Six Ω ids) (nd : ids.Nodup) (pos : 0 < mass Ω)
    (f : Signal) :
    variance ids (coef Ω f) ≤ 12*mass Ω^2*(mass Ω^2-energy ids (coef Ω f)) := by
  let a := coef Ω f
  let m := mass Ω
  let d := energy ids a
  obtain ⟨p,q,r⟩ := moments h a ids (List.Subset.refl _) nd
  have s := sle Ω (fun x _ => sos m d (lin ids a x) (f x))
  simp only [sa,ss,sl,konst] at s
  unfold mom at p q
  unfold a at s p q
  rw [proj,p,q,Int.mul_left_comm (m^2) (mass Ω) d,Int.mul_left_comm (m^2) (mass Ω) (d^2)] at s
  exact simplify_sos _ _ _ _ pos (energy_le h nd pos f) r s
end Audit.Spec
