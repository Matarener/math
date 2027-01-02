import MCSPAudit.RRFinal
namespace Audit.C8.WS
open RR Inner F512 Classical
variable {β R : Type}

/-- Pole order zero is included. -/
noncomputable def hits (A : Pointed β R) (a : Nat) :=
  (List.range (a+1)).filter (fun i => decide (occurs A i))

theorem hit_size (A : Pointed β R) (a : Nat) :
    (hits A a).length = a+1-gaps A a := by
  induction a with
  | zero =>
    have h : occurs A 0 := ⟨_, A.c0 nilV⟩
    simp [hits,List.range_succ,gaps,h]
  | succ a ih =>
    unfold hits at *
    rw [List.range_succ,List.filter_append,List.length_append,ih,gaps]
    have u := gap_le A a
    by_cases h : occurs A (a+1) <;> simp [h] <;> omega

theorem below (A : Pointed β R) {s : List Nat} {a}
    (d : s.Nodup) (b : ∀ x ∈ s, x ≤ a ∧ occurs A x) :
    s.length ≤ a+1-gaps A a := by
  rw [← hit_size]
  apply fits d
  intro x h
  obtain ⟨u,v⟩ := b x h
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true v⟩

theorem occurs_add (A : Pointed β R) {n m} (x : occurs A n) (y : occurs A m) :
    occurs A (n+m) := by
  by_cases p : n = 0
  · rwa [p,Nat.zero_add]
  by_cases q : m = 0
  · rwa [q,Nat.add_zero]
  obtain ⟨f,h⟩ := x
  obtain ⟨w,e⟩ := y
  exact ⟨A.times f w, by
    rw [A.principal,h,e]
    · intro z; rw [z,A.c0] at h; omega
    · intro z; rw [z,A.c0] at e; omega⟩

theorem multiple (A : Pointed β R) {n} (x : occurs A n) (k : Nat) : occurs A (n*k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact ⟨_,A.c0 nilV⟩
  | succ k ih => rw [Nat.mul_succ]; exact occurs_add A ih x

/-- A constructive list of witnesses suffices. -/
theorem sufficient (A : Pointed β R) {s : List Nat} {a n}
    (d : s.Nodup) (b : ∀ x ∈ s, x ≤ a ∧ occurs A x) (h : n ≤ 9*s.length) :
    n ≤ 9*(a+1-gaps A a) := Nat.le_trans h (Nat.mul_le_mul_left 9 (below A d b))

end Audit.C8.WS
