import MCSPAudit.SAFix
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

theorem add_back (x v : Bits) : add x (add x v) = v := by
  funext i; simp [add]

theorem plus_zero (x : Bits) : add x zero = x := by funext i; simp [add,zero]

theorem span_off {js : List Column} {x} (s : Span ids js x) (i : Nat) (h : i ∉ ids) :
    x i = false := by
  induction s with
  | plus _ _ a b => simp [add,a,b]
  | _ => simp [mc,ma,mb,one,h]

theorem coset_exists (ids : Row) (nd : ids.Nodup) (js : List Column) (o : Bits) :
    ∃ Ω, Ω.Nodup ∧ Coset Ω ids js o := by
  obtain ⟨l,_,mem⟩ := enumeration nd
  apply unique_list (l.map (add o))
  intro x h
  refine List.mem_map.mpr ⟨add o x,(mem _).mpr ?_,add_back o x⟩
  intro i a
  exact byContradiction (fun b => by rw [span_off h _ b] at a; contradiction)

theorem domain {js : List Column} {o} (h : Coset Ω ids js o) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i, x i ≠ y i → i ∈ ids := by
  intro x hx y hy i ne
  apply byContradiction
  intro m
  have e := span_off (coset_span h x hx y hy) i m
  simp [add,ne] at e

theorem mem_base {js : List Column} {o} (h : Coset Ω ids js o) : o ∈ Ω := by
  apply (h o).mpr
  rw [show add o o = add (one ids) (one ids) by funext i; simp [add]]
  exact .plus .unit .unit

noncomputable def normalized (o : Bits) (Ω : List Bits) (c : Signal) : Signal :=
  fun x => if x ∈ Ω then c x ^^ c o else false

theorem norm_eq {o : Bits} {c d : Signal} :
    normalized o Ω c = normalized o Ω d ↔ ∀ x ∈ Ω, (c x ^^ c o) = (d x ^^ d o) := by
  constructor
  · intro e x hx; simpa [normalized,hx] using congrFun e x
  · intro h; funext x; by_cases a : x ∈ Ω <;> simp [normalized,a,h]

theorem finite_patterns (xs : List Bits) :
    ∃ l : List Signal, ∀ f : Signal, (∀ x, x ∉ xs → f x = false) → f ∈ l := by
  induction xs with
  | nil =>
    refine ⟨[blank],fun f h => List.mem_singleton.mpr ?_⟩
    funext x; exact h _ (by simp)
  | cons x xs ih =>
    obtain ⟨l,e⟩ := ih
    let ins := fun (f : Signal) (y : Bits) => if y = x then true else f y
    refine ⟨l ++ l.map ins,?_⟩
    intro f h
    let g := fun y => if y = x then false else f y
    have t : g ∈ l := e _ (fun y hy => by
      by_cases b : y = x
      · simp [g,b]
      · simp [g,b,h y (by simp [hy,b])])
    cases z : f x
    · exact List.mem_append.mpr (.inl ((show g = f by
        funext y; by_cases a : y = x <;> simp [g,a,z]) ▸ t))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨g,t,by
        funext y; by_cases a : y = x <;> simp [ins,g,a,z]⟩))

end Audit.Sampling
