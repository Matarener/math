import MCSPAudit.WSGrowth
namespace Audit.C8.WS
open RR Inner F512 Classical
variable {β R : Type}

/-- Numerical recursion for the second Garcia--Stichtenoth tower.
m=1 is the rational base. Field size is q squared. -/
def conductor (q m : Nat) := q^m - q^((m+1)/2)

def gs (q : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | m+1, x => conductor q (m+1) ≤ x ∨ ∃ y, x = q*y ∧ gs q m y

theorem tail_count (q m a : Nat) (A : Pointed β R)
    (includeGS : ∀ x, gs q m x → occurs A x) :
    a+1-conductor q m ≤ a+1-gaps A a := by
  let c := conductor q m
  let l := (List.range (a+1-c)).map (fun i => i+c)
  have e : l.length = a+1-c := by simp [l]
  change a+1-c ≤ _
  rw [← e]
  apply below A (map_nd List.nodup_range _ (fun _ _ h => Nat.add_right_cancel h))
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have t : i < a+1-c := List.mem_range.mp hi
  refine ⟨by omega,includeGS _ ?_⟩
  cases m with
  | zero => trivial
  | succ => exact Or.inl (Nat.le_add_left _ _)

theorem square_field_test : ¬ ∃ q : Nat, q*q = 512 := by
  rintro ⟨q,e⟩
  by_cases h : q ≤ 22
  · have := Nat.mul_le_mul h h; omega
  · have t : 23 ≤ q := by omega
    have := Nat.mul_le_mul t t; omega

theorem small_gs (m x : Nat) (h : gs 16 (m+1) x)
    (cut : 283*x ≤ 210*16^(m+1)) :
    ∃ k, k ≤ 11 ∧ x = 16^m*k := by
  induction m generalizing x with
  | zero => exact ⟨x,by simp at cut; omega,by simp⟩
  | succ m ih =>
    rw [gs] at h
    rcases h with bad|⟨y,rfl,t⟩
    · unfold conductor at bad
      have p := Nat.pow_le_pow_right (by decide : 0 < 16)
        (show (m+1+1+1)/2 ≤ m+1 by omega)
      have v : 0 < 16^(m+1) := Nat.pow_pos (by decide)
      rw [Nat.pow_succ 16 (m+1)] at bad cut
      omega
    · rw [Nat.pow_succ 16 (m+1)] at cut
      obtain ⟨k,b,e⟩ := ih y t (by omega)
      exact ⟨k,b,by rw [e,Nat.pow_succ]; ac_rfl⟩

end Audit.C8.WS
