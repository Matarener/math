import MCSPAudit.SAInner
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

variable {inputs : List Bits} {s : Nat}

theorem translate {f : Nat → Nat} (dom : ∀ i, f i ∈ ids ↔ i ∈ ids)
    (raw : ∀ a ∈ inputs, ∃ t, ∀ i ∈ ids, a (f i) = (a i ^^ t))
    {x : Bits} (hx : Yes ids inputs s x) : Yes ids inputs s (x ∘ f) := by
  have base : reindex ids f (initial inputs) (initial inputs) := by
    rintro x (rfl|rfl|⟨a,ha,rfl|rfl⟩)
    · exact ⟨_,.inl rfl,fun _ _ => rfl⟩
    · exact ⟨_,.inr (.inl rfl),fun _ _ => rfl⟩
    · obtain ⟨t,e⟩ := raw x ha
      cases t
      · exact ⟨x,.inr (.inr ⟨x,ha,.inl rfl⟩),fun i hi => by simp [e i hi]⟩
      · exact ⟨_,.inr (.inr ⟨x,ha,.inr rfl⟩),fun i hi => by simp [e i hi]⟩
    · obtain ⟨t,e⟩ := raw a ha
      cases t
      · exact ⟨_,.inr (.inr ⟨a,ha,.inr rfl⟩),fun i hi => by simp [e i hi]⟩
      · exact ⟨a,.inr (.inr ⟨a,ha,.inl rfl⟩),fun i hi => by simp [e i hi]⟩
  obtain ⟨V,c,y,hy,rfl⟩ := hx
  obtain ⟨Q,w,h⟩ := c.move f base
  obtain ⟨z,hz,e⟩ := h y hy
  refine ⟨Q,w,z,hz,?_⟩
  funext i
  by_cases hi : i ∈ ids
  · simp [clamp,one,dom,hi,e i hi]
  · simp [clamp,one,dom,hi]

theorem symmetric (a : Addresses ids inputs) (s : Nat) :
    Symmetric ids (mcsp ids inputs s) := by
  intro i hi j hj
  let t := fun x : Bits => x j ^^ x i
  have pick (k) : ∃ l, (k ∈ ids → l ∈ ids ∧ ∀ x ∈ inputs, x l = (x k ^^ t x)) ∧
      (k ∉ ids → l = k) := by
    by_cases h : k ∈ ids
    · obtain ⟨l,m,e⟩ := a.full (fun x => x k ^^ t x)
      exact ⟨l,fun _ => ⟨m,fun x hx => (e x hx).symm⟩,fun b => absurd h b⟩
    exact ⟨k,fun u => absurd u h,fun _ => rfl⟩
  let f := fun k => choose (pick k)
  have m (k) (h : k ∈ ids) : f k ∈ ids := ((choose_spec (pick k)).1 h).1
  have e (k) (h : k ∈ ids) (x) (hx : x ∈ inputs) :
      x (f k) = (x k ^^ t x) := ((choose_spec (pick k)).1 h).2 _ hx
  have inv (k) : f (f k) = k := by
    by_cases h : k ∈ ids
    · exact a.sep _ (m _ (m _ h)) _ h (fun x hx => by rw [e _ (m _ h) x hx,e k h x hx]; simp)
    · have z : f k = k := (choose_spec (pick k)).2 h
      rw [z,z]
  have dom (k) : f k ∈ ids ↔ k ∈ ids :=
    ⟨fun h => inv k ▸ m _ h,m k⟩
  have raw : ∀ x ∈ inputs, ∃ b, ∀ k ∈ ids, x (f k) = (x k ^^ b) :=
    fun x hx => ⟨t x,fun k hk => e k hk x hx⟩
  refine ⟨f,a.sep _ (m _ hj) i hi (fun x hx => by rw [e _ hj x hx]; simp [t]),
    inv,invol_perm ids a.nd f m (fun k _ => inv k),?_⟩
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [mcsp,decide_eq_true_eq]
  exact ⟨fun h => by simpa [Function.comp_def,inv] using translate dom raw h,
    fun h => translate dom raw h⟩

end Audit.Sampling
