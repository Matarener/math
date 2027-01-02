import MCSPAudit.RRLocal
namespace Audit.C8.RR
open Inner F512 Classical Spec Spec.Test
variable {P g : Nat → Nat} {d₀ : Nat}

/-- 748/37 lies strictly between 283/14 and 465/23. -/
theorem ratios : 748*23 < 37*465 ∧ 283*37 < 14*748 ∧
    283*74 ≥ 45*465 ∧ 282*74 < 45*465 := by decide

theorem constants283 (L g n : Nat) (p : 1 ≤ n) (big : 34000*n ≤ L)
    (ratio : 748*g ≤ 37*(L+1)) :
    let a := (14*L)/283
    17*a < L ∧ n ≤ 9*(a+1-g) ∧ n ≤ 45*L ∧ 45*L ≤ 283*(L-17*a) := by
  dsimp only
  omega

/-- Take the first sufficiently large level on a tail with the desired
ratio. No monotonicity of the number of rational places is needed. -/
theorem choose_level (a : Asymptotic P g d₀) :
    ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ∃ i, 34000*n ≤ P i - 1 ∧
      P i - 1 ≤ C*n ∧ 748*g i ≤ 37*P i := by
  obtain ⟨k,h⟩ := a.lower 748 37 (by decide) ratios.1
  refine ⟨P k + 34000*d₀,?_⟩
  intro n p
  obtain ⟨r,u⟩ := a.growth (34000*n + 1)
  have existsLevel : ∃ j, 34000*n ≤ P (k+j)-1 := by
    have := u (k+r) (by omega)
    have := h (k+r) (by omega)
    exact ⟨r,by omega⟩
  obtain ⟨j,b,least⟩ := Guards.minimum existsLevel
  refine ⟨k+j,b,?_,h _ (by omega)⟩
  cases j with
  | zero =>
    have e := Nat.mul_le_mul_left (P k + 34000*d₀) p
    rw [Nat.mul_one] at e
    rw [Nat.add_zero]; omega
  | succ j =>
    have small : P (k+j) ≤ 34000*n := by
      apply Nat.le_of_not_gt; intro t
      have := least j (by omega)
      omega
    have t := Nat.le_trans (step_bound a.places (k+j)) (Nat.mul_le_mul_left d₀ small)
    rw [Nat.mul_left_comm,← Nat.mul_assoc] at t
    rw [Nat.add_mul,← Nat.add_assoc]; omega

noncomputable def used (F : Family) (i : Nat) :=
  gaps (F.data i) (14*(F.points i).pts.length / 283)

theorem used_le (F : Family) (i : Nat) : used F i ≤ localGaps F i :=
  gap_mono _ (by omega)

theorem supply283 (F : Family) (a : Asymptotic (points F) g d₀)
    (b : ∀ i, used F i ≤ g i) : ∃ K, Supply F K 283 := by
  obtain ⟨C,h⟩ := choose_level a
  refine ⟨45*C,?_⟩
  intro n p
  obtain ⟨i,w,k,r⟩ := h n p
  let L := (F.points i).pts.length
  obtain ⟨t,c,l,v⟩ := constants283 L (used F i) n p w
    (Nat.le_trans (Nat.mul_le_mul_left 748 (b i)) r)
  exact ⟨i,14*L/283,t,c,l,by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 45 k,v⟩

theorem spectrum283 (F : Family) (a : Asymptotic (points F) g d₀)
    (b : ∀ i, used F i ≤ g i) :
    ∃ K : Nat, ∀ m h : Nat, 1 ≤ m → 1 ≤ h →
    ∃ (β : Type) (B : Grid β) (E : Code (Fin m) β) (d s : Nat),
      Fast m h K 283 B E d ∧ Cost E s ∧ s^h ≤ (2*h*(2*K)^h)^h*m^(h+1) ∧
      ∀ (v : Fin m → Column) (ids : Row) (inputs Ω : List Bits),
        Ready ids inputs (finGrid m) v → SampleSpace Ω ids (columns B E v) inputs →
        Data Ω ids (columns B E v) d ∧
        Spectrum Ω ids (noise ids (columns B E v)) (48*(d:Int)) ∧
        ∀ u : Packing.Signal, let ns := noise ids (columns B E v)
          3*mass ns*(mass Ω^2-energy ids (coef Ω u)) ≤
          4*(283^h : Nat)*(mass ns*mass Ω^2+2*mass Ω*corr Ω ns u) := by
  obtain ⟨K,s⟩ := supply283 F a b
  exact ⟨K,local_spectrum s⟩
end Audit.C8.RR
