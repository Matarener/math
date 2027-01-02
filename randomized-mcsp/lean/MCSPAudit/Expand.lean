import MCSPAudit.Six
namespace Audit.Spec
def mom (Ω : List Bits) (t : List Nat) (a : Nat → Int) (k : Nat) :=
  sm Ω (fun x => lin t a x ^ k)

theorem expand2 {Ω ids} (h : Six Ω ids) {i : Nat} (hi : i ∈ ids)
    (t : List Nat) (sub : t ⊆ ids) (ne : i ∉ t) (a : Nat → Int) :
    mom Ω (i::t) a 2 = mass Ω * a i^2 + mom Ω t a 2 := by
  calc
    _ = sm Ω (fun x => a i^2 +
          (2*a i^1) * (z i x * lin t a x ^ 1) +
          lin t a x ^ 2) := by
      apply seq
      intro x _
      rw [show lin (i::t) a x = a i * z i x + lin t a x from sc ..]
      unfold z sign
      split <;> grind
    _ = _ := by
      simp only [sa,sl,konst,odd_zero h hi t sub ne a 1 (by decide),mom,Int.mul_zero,Int.add_zero]

theorem expand4 {Ω ids} (h : Six Ω ids) {i : Nat} (hi : i ∈ ids)
    (t : List Nat) (sub : t ⊆ ids) (ne : i ∉ t) (a : Nat → Int) :
    mom Ω (i::t) a 4 = mass Ω * a i^4 + (6*a i^2) * mom Ω t a 2 + mom Ω t a 4 := by
  calc
    _ = sm Ω (fun x => a i^4 +
          (4*a i^3) * (z i x * lin t a x ^ 1) +
          (6*a i^2) * (lin t a x ^ 2) +
          (4*a i^1) * (z i x * lin t a x ^ 3) +
          lin t a x ^ 4) := by
      apply seq
      intro x _
      rw [show lin (i::t) a x = a i * z i x + lin t a x from sc ..]
      unfold z sign
      split <;> grind
    _ = _ := by
      simp only [sa,sl,konst,odd_zero h hi t sub ne a 1 (by decide),odd_zero h hi t sub ne a 3 (by decide),mom,Int.mul_zero,Int.add_zero]

theorem expand6 {Ω ids} (h : Six Ω ids) {i : Nat} (hi : i ∈ ids)
    (t : List Nat) (sub : t ⊆ ids) (ne : i ∉ t) (a : Nat → Int) :
    mom Ω (i::t) a 6 = mass Ω * a i^6 + (15*a i^4) * mom Ω t a 2 + (15*a i^2) * mom Ω t a 4 + mom Ω t a 6 := by
  calc
    _ = sm Ω (fun x => a i^6 +
          (6*a i^5) * (z i x * lin t a x ^ 1) +
          (15*a i^4) * (lin t a x ^ 2) +
          (20*a i^3) * (z i x * lin t a x ^ 3) +
          (15*a i^2) * (lin t a x ^ 4) +
          (6*a i^1) * (z i x * lin t a x ^ 5) +
          lin t a x ^ 6) := by
      apply seq
      intro x _
      rw [show lin (i::t) a x = a i * z i x + lin t a x from sc ..]
      unfold z sign
      split <;> grind
    _ = _ := by
      simp only [sa,sl,konst,odd_zero h hi t sub ne a 1 (by decide),odd_zero h hi t sub ne a 3 (by decide),odd_zero h hi t sub ne a 5 (by decide),mom,Int.mul_zero,Int.add_zero]
end Audit.Spec
