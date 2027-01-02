import MCSPAudit.Sums
namespace Audit.Spec

def mon : List Nat → Bits → Int
  | [],_ => 1
  | i::js,x => z i x * mon js x

/-- Cancellation needed from six-wise uniformity, with repeated factors allowed. -/
def Six (Ω : List Bits) (ids : List Nat) :=
  ∀ i ∈ ids, ∀ js : List Nat, js ⊆ ids → i ∉ js → js.length ≤ 5 →
    sm Ω (fun x => z i x * mon js x) = 0

theorem vanish {Ω ids} (h : Six Ω ids) {i : Nat} (hi : i ∈ ids)
    (t : List Nat) (sub : t ⊆ ids) (ne : i ∉ t) (a : Nat → Int) (k : Nat)
    (js : List Nat) (sj : js ⊆ t) (le : js.length+k ≤ 5) :
    sm Ω (fun x => z i x * mon js x * lin t a x ^ k) = 0 := by
  induction k generalizing js with
  | zero =>
    simpa using h i hi js (List.Subset.trans sj sub) (fun e => ne (sj e)) le
  | succ k ih =>
    calc
      _ = sm Ω (fun x => sm t (fun j =>
          a j * (z i x * mon (j::js) x * lin t a x ^ k))) := by
        apply seq
        intro x _
        rw [Int.pow_succ]
        conv => lhs; arg 2; arg 2; unfold lin
        rw [← Int.mul_assoc,← sl]
        apply seq
        intro j _
        simp only [mon]; grind
      _ = sm t (fun _ => 0) := by
        rw [swap]
        apply seq
        intro j hj
        rw [sl,ih (j::js) (List.cons_subset.mpr ⟨hj,sj⟩) (by simp; omega)]
        simp
      _ = 0 := by simp [konst]

theorem odd_zero {Ω ids} (h : Six Ω ids) {i : Nat} (hi : i ∈ ids)
    (t : List Nat) (sub : t ⊆ ids) (ne : i ∉ t) (a : Nat → Int) (k : Nat) (le : k ≤ 5) :
    sm Ω (fun x => z i x * lin t a x ^ k) = 0 := by
  simpa only [mon,Int.mul_one] using vanish h hi t sub ne a k [] (by simp) (by simpa)
end Audit.Spec
