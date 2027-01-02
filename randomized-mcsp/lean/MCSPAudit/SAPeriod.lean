import MCSPAudit.SAMasks
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

def Period (truth : Signal) (v : Bits) := ∀ x, truth (add x v) = truth x

/-- A triangular family of translations suffices. Each fresh coordinate
doubles an explicit list of distinct positives. -/
theorem double_orbit {k : Nat} (light : ∀ i ∈ ids, ∃ v,
    Period truth v ∧ v i = true ∧ Packing.weight ids v ≤ r)
    (room : k*r < ids.length) (yes : truth zero = true) :
    ∃ l : List Bits, l.Nodup ∧ l.length = 2^(k+1) ∧ ∀ x ∈ l, truth x = true := by
  have grow (n : Nat) (le : n ≤ k+1) :
      ∃ (l : List Bits) (u : Bits), l.Nodup ∧ l.length = 2^n ∧
        Packing.weight ids u ≤ n*r ∧ ∀ x ∈ l, truth x = true ∧ ∀ i, u i = false → x i = false := by
    induction n with
    | zero =>
      refine ⟨[zero],zero,by simp,by simp,?_,by simp [yes]⟩
      simp [Packing.weight,zero]
    | succ n ih =>
      obtain ⟨l,u,d,z,w,h⟩ := ih (by omega)
      have small := Nat.le_trans w (Nat.mul_le_mul_right r (by omega : n ≤ k))
      obtain ⟨i,hi,e⟩ : ∃ i ∈ ids, u i = false := by
        apply byContradiction
        intro bad
        have eq := List.filter_eq_self.mpr (show ∀ i ∈ ids, u i = true from
          fun i hi => by cases e : u i; exact False.elim (bad ⟨i,hi,e⟩); rfl)
        unfold Packing.weight at small
        rw [List.countP_eq_length_filter,eq] at small; omega
      obtain ⟨v,p,t,b⟩ := light i hi
      let f := fun x => add x v
      have inj : ∀ x y, f x = f y → x = y := by
        intro x y eq
        funext j
        have := congrFun eq j
        simp only [f,add] at this
        cases a : v j <;> simpa [a] using this
      refine ⟨l ++ l.map f,fun j => u j || v j, List.nodup_append.mpr
        ⟨d,map_nd d f inj,?_⟩,by simp [z,Nat.pow_succ,Nat.mul_two],?_,?_⟩
      · intro x hx y hy eq
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
        have q := congrFun eq i
        simp [f,add,t,(h x hx).2 i e,(h a ha).2 i e] at q
      · rw [Nat.succ_mul]
        exact Nat.le_trans (count_or ids u v) (Nat.add_le_add w b)
      · intro x hx
        rcases List.mem_append.mp hx with hx|hx
        · exact ⟨(h x hx).1,fun j q => (h x hx).2 j (by simp at q; exact q.1)⟩
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        refine ⟨(p a).trans (h a ha).1,?_⟩
        intro j q
        simp at q
        simp [f,add,(h a ha).2 j q.1,q.2]
  obtain ⟨l,_,d,e,_,h⟩ := grow _ (Nat.le_refl _)
  exact ⟨l,d,e,fun x hx => (h x hx).1⟩

def Symmetric (ids : Row) (truth : Signal) :=
  ∀ i ∈ ids, ∀ j ∈ ids, ∃ f : Nat → Nat,
    f j = i ∧ (∀ a, f (f a) = a) ∧ (ids.map f).Perm ids ∧
      ∀ x : Bits, truth (fun a => x (f a)) = truth x

theorem no_period (sym : Symmetric ids truth) (yes : truth zero = true)
    (all : ∀ x, truth x = true → x ∈ A) (cap : A.length < 2^(b+1))
    (room : b*r < ids.length) (v : Bits) (hv : Short ids r v) :
    ∃ x, truth (add x v) ≠ truth x := by
  apply byContradiction
  intro bad
  have p : Period truth v := fun x => byContradiction (fun q => bad ⟨x,q⟩)
  obtain ⟨i,hi,t⟩ := hv.2.1
  have light (j) (hj : j ∈ ids) :
      ∃ u, Period truth u ∧ u j = true ∧ Packing.weight ids u ≤ r := by
    obtain ⟨f,e,inv,perm,fixed⟩ := sym i hi j hj
    refine ⟨fun a => v (f a),?_,by simp [e,t],?_⟩
    · intro x
      rw [← fixed (add x _),← fixed x]
      simpa only [add,inv] using p (fun a => x (f a))
    · change ids.countP (v ∘ f) ≤ r
      rw [← List.countP_map,perm.countP_eq]
      exact hv.2.2
  obtain ⟨l,d,e,h⟩ := double_orbit light room yes
  have := C8.fits d (show l ⊆ A from fun x hx => all _ (h x hx))
  omega

end Audit.Sampling
