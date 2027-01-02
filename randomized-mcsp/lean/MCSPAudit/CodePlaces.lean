import MCSPAudit.CodeFilter
namespace Audit.C8
open Inner
variable {P g : Nat → Nat} {d₀ : Nat}

/-- The second coordinate numbers a rational place within its fibre. -/
def Restriction (P : Nat → Nat) (d₀ : Nat) :=
  ∀ i, ∃ r : Fin (P (i+1)) → Fin (P i) × Fin d₀, ∀ x y, r x = r y → x = y

theorem fits {α : Type} [DecidableEq α] {l r : List α} (nd : l.Nodup) (sub : l ⊆ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    have h : a ∈ r := sub (by simp)
    have k := ih n (r := r.erase a) (by
      intro x hx
      exact (List.mem_erase_of_ne (show x ≠ a by intro e; exact ne (e ▸ hx))).mpr
        (sub (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase_of_mem h] at k
    have := List.length_pos_of_mem h
    simp; omega

theorem step_bound (r : Restriction P d₀) (i : Nat) : P (i+1) ≤ d₀*P i := by
  obtain ⟨f,inj⟩ := r i
  have a := map_nd (finGrid (P (i+1))).nd f inj
  let B := cross (finGrid (P i)) (finGrid d₀)
  have sub : (finGrid (P (i+1))).pts.map f ⊆ B.pts := fun x _ => B.full x
  have e := fits a sub
  rw [List.length_map] at e
  have q : B.pts.length = P i*d₀ := by
    unfold B; rw [cross_size]
    simp [finGrid]
  rw [q] at e
  simpa [finGrid,Nat.mul_comm] using e

structure Asymptotic (P g : Nat → Nat) (d₀ : Nat) : Prop where
  growth : ∀ n, ∃ k, ∀ i, k ≤ i → n ≤ g i
  lower : ∀ p q : Nat, 0 < q → p*23 < q*465 → ∃ k, ∀ i, k ≤ i → p*g i ≤ q*P i
  places : Restriction P d₀

theorem tower_tail (a : Asymptotic P g d₀) :
    ∃ k, Tower (fun i => P (k+i)) (fun i => g (k+i)) d₀ := by
  obtain ⟨u,hu⟩ := a.growth 5
  obtain ⟨v,hv⟩ := a.lower 101 5 (by decide) field_constants.1
  refine ⟨u+v,?_,?_,?_,?_⟩
  · intro i
    have h := hu (u+v+i) (by omega)
    have e := hv (u+v+i) (by omega)
    omega
  · intro i; exact hv _ (by omega)
  · intro i; exact step_bound a.places (u+v+i)
  · intro n
    obtain ⟨w,hw⟩ := a.growth n
    exact ⟨w,by
      have h := hw (u+v+w) (by omega)
      have e := hv (u+v+w) (by omega)
      omega⟩

theorem tail_filter {b} (f : FilteredTower P g b) (k : Nat) :
    FilteredTower (fun i => P (k+i)) (fun i => g (k+i)) b :=
  fun i => f (k+i)
end Audit.C8
