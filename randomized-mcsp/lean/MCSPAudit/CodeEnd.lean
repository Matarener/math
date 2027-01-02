import MCSPAudit.CodeExample
import MCSPAudit.CodePlaces

namespace Audit.C8
open Spec Spec.Test Inner
variable {m h : Nat} {P g : Nat → Nat} {d₀ : Nat}

/-- One choice of systematic circuit works simultaneously for every
admissible list of pairs and every admissible sampling space. -/
theorem pipeline (t : Tower P g d₀) (ag : Proposition15 P g)
    (pm : 1 ≤ m) (ph : 1 ≤ h) :
    let K := 45*(P 0+20*d₀)
    ∃ (β : Type) (B : Grid β) (E : Code (Fin m) β) (d s : Nat),
      Fast m h K 810 B E d ∧ Cost E s ∧ s^h ≤ (2*h*(2*K)^h)^h*m^(h+1) ∧
      ∀ (v : Fin m → Column) (ids : Row) (inputs Ω : List Bits),
        Ready ids inputs (finGrid m) v → SampleSpace Ω ids (columns B E v) inputs →
        Data Ω ids (columns B E v) d ∧
        Spectrum Ω ids (noise ids (columns B E v)) (48*(d:Int)) ∧
        ∀ u : Packing.Signal, let ns := noise ids (columns B E v)
          3*mass ns*(mass Ω^2-energy ids (coef Ω u)) ≤
          4*(810^h : Nat)*(mass ns*mass Ω^2+2*mass Ω*corr Ω ns u) := by
  obtain ⟨β,B,E,d,f⟩ := section_eight t ag pm ph
  obtain ⟨s,c,b⟩ := fast_bound f
  exact ⟨β,B,E,d,s,f,c,b,fun _ _ _ _ a q =>
    ⟨from_code a f.apart f.pos f.le q,coupling f a q,spectral_gap f a q⟩⟩

theorem via_outer (t : Tower P g d₀) (l : List Op) (ag : Evaluations P g (mix l))
    (pm : 1 ≤ m) (ph : 1 ≤ h) :
    ∃ (β : Type) (B : Grid β) (E : Code (Fin m) β) (d : Nat),
      Fast m h (45*(P 0+20*d₀)) 810 B E d ∧
      ∀ (v : Fin m → Column) (ids : Row) (inputs Ω : List Bits),
        Ready ids inputs (finGrid m) v → SampleSpace Ω ids (columns B E v) inputs →
        Spectrum Ω ids (noise ids (columns B E v)) (48*(d:Int)) := by
  obtain ⟨β,B,E,d,s,f,_,_,q⟩ := pipeline t (concatenate (decoder l) ag) pm ph
  exact ⟨β,B,E,d,f,fun v ids inputs Ω r u => (q v ids inputs Ω r u).2.1⟩

/-- Starting with the asymptotic tower and the filtered spaces, the
constant K is fixed before the choice of message length or tensor order. -/
theorem tower_to_spectrum {b : Product9} (a : Asymptotic P g d₀)
    (spaces : FilteredTower P g b) (l : List Op) (local_map : mix l = polar b) :
    ∃ K : Nat, ∀ m h : Nat, 1 ≤ m → 1 ≤ h →
    ∃ (β : Type) (B : Grid β) (E : Code (Fin m) β) (d s : Nat),
      Fast m h K 810 B E d ∧ Cost E s ∧ s^h ≤ (2*h*(2*K)^h)^h*m^(h+1) ∧
      ∀ (v : Fin m → Column) (ids : Row) (inputs Ω : List Bits),
        Ready ids inputs (finGrid m) v → SampleSpace Ω ids (columns B E v) inputs →
        Data Ω ids (columns B E v) d ∧
        Spectrum Ω ids (noise ids (columns B E v)) (48*(d:Int)) ∧
        ∀ u : Packing.Signal, let ns := noise ids (columns B E v)
          3*mass ns*(mass Ω^2-energy ids (coef Ω u)) ≤
          4*(810^h : Nat)*(mass ns*mass Ω^2+2*mass Ω*corr Ω ns u) := by
  obtain ⟨k,t⟩ := tower_tail a
  exact ⟨45*(P (k+0)+20*d₀),fun _ _ pm ph =>
    pipeline t (from_layers (tail_filter spaces k) l local_map) pm ph⟩

theorem example_spectrum {v : Fin 3 → Column} {ids : Row} {inputs Ω : List Bits}
    (r : Ready ids inputs (finGrid 3) v)
    (s : SampleSpace Ω ids (columns (finGrid 7) Example.simplex v) inputs) :
    Spectrum Ω ids (noise ids (columns (finGrid 7) Example.simplex v)) 96 :=
  coupling Example.instance_fast r s
end Audit.C8
