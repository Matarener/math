import MCSPAudit.SAMain
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

/-- Any nontrivial affine-uniform list without repetitions has even size. -/
theorem even_size (d : Ω.Nodup) (u : Uniform Ω) (n : 2 ≤ Ω.length) :
    ∃ k : Nat, 2*k = Ω.length := by
  obtain ⟨x,y,t,e⟩ : ∃ x y t, Ω = x::y::t := by
    cases Ω with
    | nil => simp at n
    | cons x l =>
      cases l with
      | nil => simp at n
      | cons y t => exact ⟨x,y,t,rfl⟩
  have ne : x ≠ y := by
    intro a
    rw [e] at d
    exact (List.nodup_cons.mp d).1 (by simp [a])
  obtain ⟨i,m⟩ : ∃ i, x i ≠ y i := by
    apply byContradiction
    exact fun q => ne (funext fun i => byContradiction fun h => q ⟨i,h⟩)
  have b := balanced_of_rich Ω [i] u (by
    intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨x,by simp [e],y,by simp [e],m⟩)
  exact ⟨_,b i List.mem_cons_self⟩

noncomputable def omitOne (truth : Signal) (seed : Bits) : Signal :=
  fun x => if seed = x then false else truth x

/-- A distribution over classifiers, with no cost or implementation claim.
Errors are false negatives only. At equality in the acceptance union bound
every realization deletes one point and destroys affine uniformity. -/
theorem boundary (nd : Ω.Nodup) (u : Uniform Ω) (big : 4 ≤ Ω.length)
    (yes : ∀ x ∈ Ω, truth x = true) :
    (∀ x, Ω.countP (fun z => omitOne truth z x != truth x) ≤ 1) ∧
    ∀ z ∈ Ω, omitOne truth z z = false ∧
      (Ω.filter (omitOne truth z)).length + 1 = Ω.length ∧
      ¬ Uniform (Ω.filter (omitOne truth z)) := by
  have count (x : Bits) : Ω.countP (fun z => decide (z = x)) =
      if x ∈ Ω then 1 else 0 := by
    clear u big yes
    induction Ω with
    | nil => simp
    | cons y l ih =>
      obtain ⟨off,d⟩ := List.nodup_cons.mp nd
      by_cases q : y = x
      · subst y; simp [off,ih d]
      · simp [q,Ne.symm q,ih d]
  constructor
  · intro x
    refine Nat.le_trans (Guards.count_le Ω _ (fun z => decide (z = x)) ?_) ?_
    · intro z _ h
      by_cases e : z = x
      · simp [e]
      · simp [omitOne,e] at h
    rw [count]; split <;> decide
  intro z hz
  have len : (Ω.filter (omitOne truth z)).length + 1 = Ω.length := by
    have e := two_counts Ω (fun x => decide (x = z))
    rw [count,if_pos hz,List.countP_eq_length_filter] at e
    have eq : Ω.filter (omitOne truth z) = Ω.filter (fun x => !decide (x = z)) := by
      apply List.filter_congr
      intro x hx
      by_cases a : z = x
      · simp [omitOne,a]
      · simp [omitOne,a,Ne.symm a,yes x hx]
    rw [eq]; omega
  refine ⟨by simp [omitOne],len,?_⟩
  intro h
  obtain ⟨k,p⟩ := even_size nd u (by omega)
  obtain ⟨j,q⟩ := even_size (List.Pairwise.filter _ nd) h (by omega)
  omega

end Audit.Sampling
