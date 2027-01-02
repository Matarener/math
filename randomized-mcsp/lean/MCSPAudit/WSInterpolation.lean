import MCSPAudit.WSProjection
namespace Audit.C8.Projection
open Spec Spec.Test Repair Cut Guards Classical
variable {α β F : Type} {ids : Row} {v : α → Column} {inputs : List Bits}
  {E : Code α β} {B : Grid β} {js : List Column} {Ω : List Bits} {r : Nat}

variable {K : Arithmetic F} {X : Nat → F}

theorem isolate (p : Powers K X ids js r)
    (inj : ∀ i ∈ ids, ∀ j ∈ ids, X i = X j → i = j)
    (i : Nat) (hi : i ∈ ids) (l : Row) (sub : l ⊆ ids) (ne : i ∉ l)
    (sm : l.length < r) :
    ∃ f, Shows K X ids js (r-l.length) f ∧ f i ≠ K.z ∧ ∀ j ∈ l, f j = K.z := by
  induction l with
  | nil =>
    refine ⟨fun _ => K.e,?_,K.ne,by simp⟩
    intro t h c
    simp only [K.unit]
    exact p t h c
  | cons j l ih =>
    rw [List.length_cons] at sm
    obtain ⟨hj,u⟩ := List.cons_subset.mp sub
    have a : i ≠ j := fun e => ne (by simp [e])
    have b : i ∉ l := fun h => ne (List.mem_cons_of_mem _ h)
    obtain ⟨f,h,k,z⟩ := ih u b (by omega)
    refine ⟨fun v => K.mul (K.plus (X v) (X j)) (f v),?_,?_,?_⟩
    · apply linear_factor
      rw [List.length_cons,show r-(l.length+1)+1 = r-l.length by omega]
      exact h
    · exact K.domain _ _ (fun e => a (inj _ hi _ hj ((K.cancel _ _).mp e))) k
    · intro v hv
      dsimp only
      rcases List.mem_cons.mp hv with rfl|h
      · rw [(K.cancel _ _).mpr rfl,K.zero']
      · rw [z v h,K.zero]

theorem delta (p : Powers K X ids js r)
    (inj : ∀ i ∈ ids, ∀ j ∈ ids, X i = X j → i = j)
    (i : Nat) (hi : i ∈ ids) (l : Row) (sub : l ⊆ ids) (ne : i ∉ l)
    (sm : l.length < r) :
    ∃ v, Span ids js v ∧ v i = true ∧ ∀ j ∈ l, v j = false := by
  obtain ⟨f,u,t,z⟩ := isolate p inj i hi l sub ne sm
  obtain ⟨c,h⟩ := K.detect _ (K.domain K.e (f i) K.ne t)
  refine ⟨_,u 0 (by omega) c,?_,?_⟩
  · simp [signal,pow,one,hi,h]
  · intro j hj
    simp [signal,z j hj,K.zero,K.read_zero]

theorem interpolate (p : Powers K X ids js r)
    (inj : ∀ i ∈ ids, ∀ j ∈ ids, X i = X j → i = j)
    (pos : 0 < Ω.length)
    (closed : ∀ x ∈ Ω, ∀ v, Span ids js v → Program.add x v ∈ Ω) :
    projects Ω ids r := by
  intro l sub le x
  induction l with
  | nil =>
    obtain ⟨y,h⟩ := List.exists_mem_of_ne_nil Ω (List.ne_nil_of_length_pos pos)
    exact ⟨y,h,by simp [EqOn]⟩
  | cons i l ih =>
    obtain ⟨hi,s⟩ := List.cons_subset.mp sub
    rw [List.length_cons] at le
    obtain ⟨y,h,e⟩ := ih s (by omega)
    by_cases q : x i = y i
    · exact ⟨y,h,fun j hj => by rcases List.mem_cons.mp hj with rfl|k; exact q; exact e _ k⟩
    have ne : i ∉ l := fun k => q (e _ k)
    obtain ⟨v,hv,b,a⟩ := delta p inj i hi l s ne le
    refine ⟨_,closed y h v hv,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|k
    · simp only [Program.add,b]
      exact (show ∀ a b : Bool, a ≠ b → a = (b ^^ true) by decide) _ _ q
    · simp [Program.add,a j k,e j k]
end Audit.C8.Projection
