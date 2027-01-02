import MCSPAudit.SADual
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

theorem invol_perm {α : Type} (l : List α) (d : l.Nodup) (f : α → α)
    (keep : ∀ x ∈ l, f x ∈ l) (inv : ∀ x ∈ l, f (f x) = x) :
    (l.map f).Perm l := by
  have nd := inj_map (f := f) d (fun x hx y hy e =>
    (inv x hx).symm.trans ((congrArg f e).trans (inv y hy)))
  apply List.perm_iff_count.mpr
  intro x
  have e : x ∈ l.map f ↔ x ∈ l := by
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact keep _ ha
    · exact fun h => List.mem_map.mpr ⟨_,keep _ h,inv _ h⟩
  have once (v : List α) (n : v.Nodup) :
      v.count x = if x ∈ v then 1 else 0 := by
    induction v with
    | nil => simp
    | cons y v ih =>
      obtain ⟨ne,d⟩ := List.nodup_cons.mp n
      by_cases q : y = x
      · subst y; simp [ih d,ne]
      · simp [ih d,q,Ne.symm q]
  simp only [once _ nd,once _ d,e]

variable {bs : List Signal} {o : Bits}
open Spec

theorem twist (d : Dual Ω o bs) (i : Nat) :
    ∃ π : Signal → Signal, (bs.map π).Perm bs ∧
      ∀ c ∈ bs, ∀ x ∈ Ω, (π c x ^^ π c o) = ((c x ^^ c o) ^^ (x i ^^ o i)) := by
  have pickRow (c : Signal) : ∃ a : Signal, c ∈ bs → a ∈ bs ∧
      ∀ x ∈ Ω, (a x ^^ a o) = ((c x ^^ c o) ^^ (x i ^^ o i)) := by
    by_cases hc : c ∈ bs
    · have u : Linear (X7.plus c (Spec.raw i)) := by
        intro x y
        simp only [X7.plus,Spec.raw,d.lin c hc x y,Program.add]
        exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d))
          by decide) _ _ _ _
      obtain ⟨a,ha,e⟩ := List.mem_map.mp (d.full _ u)
      refine ⟨a,fun _ => ⟨ha,?_⟩⟩
      intro x hx
      rw [norm_eq.mp e x hx]
      exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d))
          by decide) _ _ _ _
    exact ⟨c,fun h => absurd h hc⟩
  let π := fun c => choose (pickRow c)
  have p := fun c hc => choose_spec (pickRow c) hc
  obtain ⟨nd,inj⟩ := unmap d.nd
  refine ⟨π,invol_perm bs nd π (fun c hc => (p c hc).1) ?_,fun c hc => (p c hc).2⟩
  intro c hc
  have a := p c hc
  have b := p _ a.1
  apply inj _ b.1 _ hc
  exact norm_eq.mpr (fun x hx => by rw [b.2 x hx,a.2 x hx]; simp)

theorem dual_flip (d : Dual Ω o bs) (x : Bits) (hx : x ∈ Ω) (y : Bits)
    (hy : y ∈ Ω) (ne : x ≠ y) :
    ∃ π : Signal → Signal, (bs.map π).Perm bs ∧
    ∀ c ∈ bs, sign (π c x)*sign (π c y) = -(sign (c x)*sign (c y)) := by
  obtain ⟨i,e⟩ : ∃ i, x i ≠ y i := by
    apply byContradiction
    exact fun q => ne (funext fun i => byContradiction fun h => q ⟨i,h⟩)
  obtain ⟨π,t,a⟩ := twist d i
  refine ⟨π,t,?_⟩
  intro c hc
  exact (show ∀ a b p q u v w z k : Bool, u ≠ v →
    (a ^^ w) = ((p ^^ z) ^^ (u ^^ k)) → (b ^^ w) = ((q ^^ z) ^^ (v ^^ k)) →
    sign a * sign b = -(sign p * sign q) by decide) _ _ _ _ _ _ _ _ _
      e (a c hc x hx) (a c hc y hy)

end Audit.Sampling
