import MCSPAudit.WSInterpolation
namespace Audit.C8.Projection
open Spec Spec.Test Repair Cut Guards Classical
variable {α β F : Type} {ids : Row} {v : α → Column} {inputs : List Bits}
  {E : Code α β} {B : Grid β} {js : List Column} {Ω : List Bits} {r : Nat}

def Coset (Ω : List Bits) (ids : Row) (js : List Column) (o : Bits) :=
  ∀ x, x ∈ Ω ↔ Span ids js (Program.add o x)

variable {o : Bits}

theorem coset_pos (h : Coset Ω ids js o) : 0 < Ω.length := by
  have z : Program.add o o = Program.add (one ids) (one ids) := by
    funext i; simp [Program.add]
  exact List.length_pos_of_mem ((h o).mpr (z.symm ▸ Span.plus .unit .unit))

theorem coset_span (h : Coset Ω ids js o) (x) (hx : x ∈ Ω) (y) (hy : y ∈ Ω) :
    Span ids js (Program.add x y) := by
  have e : Program.add x y = Program.add (Program.add o x) (Program.add o y) := by
    funext i
    exact (show ∀ a b c : Bool, (b ^^ c) = ((a ^^ b) ^^ (a ^^ c)) by decide) _ _ _
  rw [e]
  exact .plus ((h _).mp hx) ((h _).mp hy)

theorem coset_closed (h : Coset Ω ids js o) (x) (hx : x ∈ Ω) (v) (hv : Span ids js v) :
    Program.add x v ∈ Ω := by
  apply (h _).mpr
  have e : Program.add o (Program.add x v) = Program.add (Program.add o x) v := by
    funext i; exact (Bool.xor_assoc _ _ _).symm
  rw [e]; exact .plus ((h _).mp hx) hv

theorem count_once {l : List Bits} (d : l.Nodup) (x : Bits) :
    l.count x = if x ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨e,n⟩ := List.nodup_cons.mp d
    by_cases q : y = x
    · subst y; simp [ih n,e]
    · simp [ih n,q,Ne.symm q]

theorem coset_uniform (h : Coset Ω ids js o) (d : Ω.Nodup) : Uniform Ω := by
  intro y hy z hz
  have keep (x) (hx : x ∈ Ω) : shift y z x ∈ Ω :=
    coset_closed h x hx _ (coset_span h y hy z hz)
  have invol (x : Bits) : shift y z (shift y z x) = x := by
    funext i; simp [shift]
  have nd := map_nd d (shift y z) (fun x t e => by rw [← invol x,e,invol])
  apply List.perm_iff_count.mpr
  intro x
  have e : x ∈ Ω.map (shift y z) ↔ x ∈ Ω := by
    constructor
    · intro p
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp p; exact keep v hv
    · exact fun p => List.mem_map.mpr ⟨_,keep x p,invol x⟩
  simp only [count_once nd,count_once d,e]

theorem from_powers {K : Arithmetic F} {X : Nat → F}
    (A : Grid α) (taps : ∀ x ∈ inputs, ∃ i, ma ids (v i) = x)
    (built : ∀ t, t < r → ∀ c, Built ids (A.pts.map v) inputs
      (signal K ids c (fun i => pow K (X i) t)))
    (inj : ∀ i ∈ ids, ∀ j ∈ ids, X i = X j → i = j)
    (h : Coset Ω ids (columns B E v) o) (nd : Ω.Nodup) :
    Uniform Ω ∧ projects Ω ids r := by
  have p : Powers K X ids (columns B E v) r :=
    fun t u c => lift_built A (lift_raw B E taps) (built t u c)
  exact ⟨coset_uniform h nd,interpolate p inj (coset_pos h) (coset_closed h)⟩
end Audit.C8.Projection
