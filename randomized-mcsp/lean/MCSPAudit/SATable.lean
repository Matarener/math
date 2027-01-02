import MCSPAudit.SAFlip
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

open Spec
variable {bs : List Signal} {o : Bits}

theorem only_one {α : Type} {l : List α} (nd : l.Nodup) {x} (hx : x ∈ l)
    (f : α → Int) (off : ∀ y ∈ l, y ≠ x → f y = 0) : sm l f = f x := by
  have p := List.perm_cons_erase hx
  rw [sperm p,sc,Spec.seq (l.erase x) (g := fun _ => 0) (by
    intro y hy
    apply off y (p.mem_iff.mpr (List.mem_cons_of_mem _ hy))
    rintro rfl
    exact (List.nodup_cons.mp (p.nodup nd)).1 hy),konst]
  simp

theorem dual_size (nd : Ω.Nodup) (ho : o ∈ Ω) (u : Uniform Ω)
    (d : Dual Ω o bs) : mass bs = mass Ω := by
  let f := fun (c : Signal) x => sign (c x)*sign (c o)
  obtain ⟨a,ha,e⟩ := List.mem_map.mp (d.full X7.blank (fun x y => by simp [X7.blank]))
  have triv (x) (hx : x ∈ Ω) : a x = a o := by
    simpa [X7.blank] using norm_eq.mp e x hx
  have rows : sm bs (fun c => sm Ω (f c)) = mass Ω := by
    rw [only_one (unmap d.nd).1 ha _ ?_]
    · rw [Spec.seq Ω (g := fun _ => 1) (by intro x hx; simp only [f,triv x hx,sprod]),konst,
        Int.mul_one]
    intro c hc ne
    obtain ⟨y,hy,n⟩ : ∃ y ∈ Ω, c y ≠ c o := by
      apply byContradiction
      intro t
      apply ne
      apply (unmap d.nd).2 c hc a ha
      apply norm_eq.mpr
      intro x hx
      have v : c x = c o := byContradiction (fun b => t ⟨x,hx,b⟩)
      simp [v,triv x hx]
    have z := sperm (u o ho y hy) (f c)
    rw [smap,Spec.seq Ω (g := fun x => (-1)*f c x) (by
      intro x _
      change sign (c (add x (add o y))) * sign (c o) = _
      rw [d.lin c hc,d.lin c hc]
      exact (show ∀ a b c : Bool, c ≠ b → sign (a ^^ (b ^^ c))*sign b =
        (-1)*(sign a*sign b) by decide) _ _ _ n),sl] at z
    omega
  rw [Spec.swap,only_one nd ho _ ?_] at rows
  · simpa only [f,sprod,konst,Int.mul_one] using rows
  intro x hx ne
  obtain ⟨π,p,k⟩ := dual_flip d x hx o ho ne
  have w := sperm p (fun c => f c x)
  rw [smap,Spec.seq bs (g := fun c => (-1)*f c x) (by
    intro c hc; simpa [f] using k c hc),sl] at w
  omega

theorem chars {js : List Column} (coset : Coset Ω ids js o) (d : Ω.Nodup)
    (nd : ids.Nodup) (pr : projects Ω ids r) (big : 2 ≤ r) :
    ∃ rest, Table Ω (basis ids rest) ∧ ∀ c ∈ rest, Linear c := by
  obtain ⟨rest,t⟩ := dual_exists nd pr big o
  exact ⟨rest,⟨d,dual_size d (mem_base coset) (coset_uniform coset d) t,
    dual_flip t⟩,fun c h => t.lin c (List.mem_append.mpr (.inr h))⟩

end Audit.Sampling
