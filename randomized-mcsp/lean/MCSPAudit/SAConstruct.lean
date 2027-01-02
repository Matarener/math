import MCSPAudit.SASupport
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

variable {α β F : Type} {inputs : List Bits} {s k n w m h J M d : Nat}
    {E : Code α β} {B : Grid β} {v : α → Column}

def innerCost (k n L : Nat) := k+2*n+4*L+1

theorem positive (aux : ∃ V, Build (initial inputs) V k ∧ ∀ i, V (v i).a ∧ V (v i).b)
    (cost : Cost E n) (limit : innerCost k n B.pts.length ≤ s)
    {x} (span : Span ids (columns B E v) x) : mcsp ids inputs s x = true := by
  obtain ⟨U,t,ports⟩ := aux
  have z : U zero := t.keep _ (.inl rfl)
  obtain ⟨V,a,left⟩ := encode cost B (fun i => (v i).a) z (fun i => (ports i).1)
  obtain ⟨W,b,right⟩ := encode cost B (fun i => (v i).b) (a.keep _ z)
    (fun i => a.keep _ (ports i).2)
  have chain := (t.chain a).chain b
  have ok : ∀ j ∈ columns B E v, W j.a ∧ W j.b := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact ⟨b.keep _ (left i),right i⟩
  obtain ⟨Q,c,x'⟩ := assemble (chain.keep _ (.inl rfl)) (chain.keep _ (.inr (.inl rfl))) ok span
  apply decide_eq_true
  exact ⟨Q,(chain.chain c).extend (by
    unfold innerCost at limit; rw [C8.columns,List.length_map]; omega),x'⟩

structure Source (ids : Row) (inputs : List Bits) (v : Fin m → Column) (k w : Nat)
    (K : Arithmetic F) (X : Nat → F) : Prop where
  addr : Addresses ids inputs
  aux : ∃ V, Build (initial inputs) V k ∧ ∀ i, V (v i).a ∧ V (v i).b
  ready : C8.Ready ids inputs (finGrid m) v
  taps : ∀ x ∈ inputs, ∃ i, ma ids (v i) = x
  powers : ∀ t, t < w → ∀ c, Built ids ((finGrid m).pts.map v) inputs
    (signal K ids c (fun i => C8.Projection.pow K (X i) t))
  distinct : ∀ i ∈ ids, ∀ j ∈ ids, X i = X j → i = j

structure Draws (Ω : List Bits) (ids : Row) (inputs : List Bits) (js : List Column)
    (s w d : Nat) : Prop where
  coset : Coset Ω ids js zero
  support : ∀ x ∈ Ω, mcsp ids inputs s x = true
  space : SampleSpace Ω ids js inputs
  proj : Spec.projects Ω ids w
  data : Data Ω ids js d

theorem construct {K : Arithmetic F} {X : Nat → F} {v : Fin m → Column}
    {E : Code (Fin m) β} (src : Source ids inputs v k w K X) (f : Fast m h J M B E d)
    (cost : Cost E n) (limit : innerCost k n B.pts.length ≤ s) (big : 2 ≤ w) :
    ∃ Ω, Draws Ω ids inputs (columns B E v) s w d := by
  obtain ⟨Ω,nd,c⟩ := coset_exists ids src.addr.nd (columns B E v) zero
  obtain ⟨u,pr⟩ := from_powers (finGrid m) src.taps src.powers src.distinct c nd
  have space : SampleSpace Ω ids (columns B E v) inputs :=
    ⟨u,coset_pos c,src.addr.nd,src.addr.full,coset_span c,coset_closed c,
      chars c nd src.addr.nd pr big⟩
  refine ⟨Ω,c,?_,space,pr,from_code src.ready f.apart f.pos f.le space⟩
  intro x hx
  apply positive src.aux cost limit
  have p := (c x).mp hx
  rwa [show add zero x = x by funext i; simp [zero,add]] at p

end Audit.Sampling
