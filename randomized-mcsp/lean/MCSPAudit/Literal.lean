import MCSPAudit.Residual
namespace Audit.Spec
open Packing Program

def mistakes (Ω : List Bits) (f : Signal) (w : Wire) :=
  sm Ω (fun x => (diff (f x) (w.read x) : Int))

theorem choose_max (ids : List Nat) (a : Nat → Int) (ne : ids ≠ []) :
    ∃ i ∈ ids, ∀ j ∈ ids, a j ≤ a i := by
  induction ids with
  | nil => contradiction
  | cons i t ih =>
    by_cases e : t = []
    · exact ⟨i,by simp,by simp [e]⟩
    obtain ⟨j,hj,k⟩ := ih e
    by_cases p : a i ≤ a j
    · refine ⟨j,by simp [hj],?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl|r
      · exact p
      · exact k u r
    refine ⟨i,by simp,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|r
    · omega
    · have := k u r; omega

theorem max_control (ids : List Nat) (a : Nat → Int) (i : Nat)
    (mx : ∀ j ∈ ids, a j^2 ≤ a i^2) :
    2*energy ids a*(energy ids a-a i^2) ≤ variance ids a := by
  have q := sle ids (f := fun j => a j^4) (g := fun j => a i^2*a j^2) (by
    intro j hj
    dsimp only
    rw [show a j^4 = (a j^2)*(a j^2) by grind]
    exact Int.mul_le_mul_of_nonneg_right (mx j hj) (sq _))
  rw [sl] at q
  unfold variance energy
  grind

theorem orient (Ω : List Bits) (f : Signal) (i : Nat) :
    ∃ w : Wire, w.src = i ∧
      let r := mass Ω - 2*mistakes Ω f w
      0 ≤ r ∧ r ≤ mass Ω ∧ r^2 = coef Ω f i^2 := by
  have aux (b : Bool) : mass Ω - 2*mistakes Ω f ⟨i,b⟩ = sign b * coef Ω f i := by
    have t := seq Ω (f := fun x => 1-2*(diff (f x) ((Wire.mk i b).read x) : Int))
      (g := fun x => sign b * (sign (f x)*sign (x i))) (by
        intro x _
        dsimp only
        rw [← sdiff]
        simp only [Wire.read]
        cases b <;> cases f x <;> cases x i <;> decide)
    rw [ss,sl,sl,konst,Int.mul_one] at t
    exact t
  let b := decide (coef Ω f i < 0)
  refine ⟨⟨i,b⟩,rfl,?_⟩
  have lo : 0 ≤ mistakes Ω f ⟨i,b⟩ := nn _ (fun _ _ => by omega)
  dsimp only
  refine ⟨?_,by omega,?_⟩ <;> rw [aux] <;> unfold b sign <;> split <;> simp_all only [decide_eq_true_eq] <;> grind

theorem numeric (m d r v : Int) (pos : 0 < m) (rp : 0 ≤ r) (le : r ≤ m)
    (vc : 2*d*(d-r^2) ≤ v) (vs : v ≤ 12*m^2*(m^2-d)) :
    m*(m-r) ≤ 13*(m^2-d) := by
  have a := Int.mul_le_mul_of_nonneg_right le rp
  have b := sq m
  by_cases e : m^2 ≤ 2*d
  · by_cases u : r^2 ≤ d
    · have q := Int.mul_le_mul_of_nonneg_right e (show 0 ≤ d-r^2 by omega)
      apply Int.le_of_mul_le_mul_left _ (Int.mul_pos pos pos)
      have k := Int.mul_le_mul_of_nonneg_left a b
      grind
    · have k := Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt pos)
      grind
  · have := Int.mul_nonneg (Int.le_of_lt pos) rp; grind

theorem literal {Ω ids} (h : Six Ω ids) (nd : ids.Nodup) (pos : 0 < mass Ω)
    (ne : ids ≠ []) (f : Signal) :
    ∃ w : Wire, w.src ∈ ids ∧
      2*mass Ω*mistakes Ω f w ≤ 13*(mass Ω^2-energy ids (coef Ω f)) := by
  obtain ⟨i,hi,mx⟩ := choose_max ids (fun i => coef Ω f i^2) ne
  obtain ⟨w,e,h1,h2,h3⟩ := orient Ω f i
  have q := max_control _ _ _ mx
  rw [← h3] at q
  have := numeric _ _ _ _ pos h1 h2 q (small_variance h nd pos f)
  exact ⟨w,e.symm ▸ hi,by grind⟩
end Audit.Spec
