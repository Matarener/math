import MCSPAudit.SAAddresses
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

def linked (P : Row) (V : List Bits) (f x : Bits) :=
  ∃ v ∈ V, ∀ i ∈ P, x i = (f i ^^ v i)

noncomputable def slice (A : List Bits) (p : Bits → Prop) :=
  A.filter (fun x => decide (p x))

theorem slice_mem {x : Bits} {p : Bits → Prop} :
    x ∈ slice A p ↔ x ∈ A ∧ p x := by simp [slice]

theorem multiplicity {L : List Bits} (nd : L.Nodup) (loc : ∀ f ∈ L, supported P f)
    (Ω : List Bits) (x : Bits) :
    (slice L (fun f => linked P Ω f x)).length ≤ Ω.length := by
  let g := fun (v : Bits) => clamp P (add x v)
  have sub : slice L (fun f => linked P Ω f x) ⊆ Ω.map g := by
    intro f hf
    obtain ⟨h,⟨v,hv,e⟩⟩ := slice_mem.mp hf
    refine List.mem_map.mpr ⟨v,hv,?_⟩
    funext i
    by_cases a : i ∈ P
    · simp [g,clamp,one,add,a,e i a]
    · have b : f i = false := Bool.eq_false_iff.mpr (fun t => a (loc f h i t))
      simp [g,clamp,one,a,b]
  simpa only [List.length_map] using C8.fits (List.Pairwise.filter _ nd) sub

open Spec
theorem count_slice (A : List Bits) (p : Bits → Prop) :
    sm A (fun x => if p x then 1 else 0) = Spec.mass (slice A p) := by
  induction A with
  | nil => simp [Spec.mass,slice]
  | cons a l ih =>
    rw [sc,ih]
    by_cases t : p a <;> simp [t,slice,Spec.mass] <;> omega

theorem thin {L : List Bits} (nd : L.Nodup) (loc : ∀ f ∈ L, supported P f)
    (small : A.length * Ω.length < L.length * 2^(b+1)) :
    ∃ f ∈ L, (slice A (linked P Ω f)).length < 2^(b+1) := by
  let rel := fun (f x : Bits) => if linked P Ω f x then (1:Int) else 0
  apply byContradiction
  intro bad
  have low : Spec.mass L * ((2^(b+1):Nat):Int) ≤ sm L (fun f => sm A (rel f)) := by
    rw [← konst]
    apply sle
    intro f hf
    unfold rel
    rw [count_slice]
    exact Int.ofNat_le.mpr (Nat.le_of_not_lt (fun q => bad ⟨f,hf,q⟩))
  have high : sm A (fun x => sm L (fun f => rel f x)) ≤ Spec.mass A * Spec.mass Ω := by
    rw [← konst]
    apply sle
    intro x _
    unfold rel
    rw [count_slice]
    exact Int.ofNat_le.mpr (multiplicity nd loc Ω x)
  rw [Spec.swap] at low
  have q := Int.le_trans low high
  simp only [Spec.mass,← Int.natCast_mul] at q
  omega

def sums : List Bits → List Bits
  | [] => [zero]
  | x::l => sums l ++ (sums l).map (add x)

theorem sums_count (l : List Bits) : (sums l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [sums,ih,Nat.pow_succ,Nat.mul_two]

theorem sums_mem {x l} (c : combo l x) : x ∈ sums l := by
  induction l generalizing x with
  | nil => exact List.mem_singleton.mpr c
  | cons a l ih =>
    obtain ⟨t,h,e⟩ := c
    rcases e with rfl|rfl
    · exact List.mem_append.mpr (.inl (ih h))
    · exact List.mem_append.mpr (.inr (List.mem_map_of_mem (ih h)))

theorem draw_size {js inputs s w d} (h : Draws Ω ids inputs js s w d) :
    Ω.length ≤ 2^(1+3*js.length) := by
  obtain ⟨_,t,_⟩ := h.space.chars
  have sub : Ω ⊆ sums (terms ids js) := by
    intro x hx
    have k := (h.coset x).mp hx
    rw [show add zero x = x by funext i; simp [zero,add]] at k
    exact sums_mem (express k)
  have q := C8.fits t.nd sub
  rwa [sums_count,show (terms ids js).length = 1+3*js.length by simp [terms]; omega] at q

end Audit.Sampling
