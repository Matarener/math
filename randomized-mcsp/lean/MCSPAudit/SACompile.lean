import MCSPAudit.SASymmetry
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

variable {U V : Bank} {α β : Type} {s n : Nat} {E : Code α β}

noncomputable def liftBits (x : Bits) : Signal := fun z => decide (∃ i, z i = true ∧ x i = true)
def read (a : Signal) : Bits := fun i => a (unitMask i)
theorem read_lift (x : Bits) : read (liftBits x) = x := by
  funext i
  simp [read,liftBits,unitMask]

theorem simulate {P : Pool} {fs : Forms} (c : Can (fun _ => True) P s fs)
    (ok : ∀ a, P a → U (read a)) :
    ∃ V, Build U V s ∧ ∀ a ∈ fs, V (read a) := by
  induction c generalizing U with
  | done a => exact ⟨_,.nil _,fun x hx => ok _ (a x hx)⟩
  | @gate p a b n fs ha hb _ _ ih =>
    obtain ⟨V,e,h⟩ := ih (U := save U (gate Bool.xor (read a) (read b))) (by
      rintro x (u|rfl)
      · exact .inl (ok x u)
      · exact .inr rfl)
    exact ⟨V,.next Bool.xor (ok a ha) (ok b hb) e,h⟩
  | skip _ ih =>
    obtain ⟨V,e,h⟩ := ih ok
    exact ⟨V,.pad e,h⟩

theorem encode (cost : Cost E s) (B : Grid β) (xs : α → Bits)
    (z : U zero) (h : ∀ i, U (xs i)) :
    ∃ V, Build U V s ∧ ∀ j, V (fun i => E.enc (fun t => xs t i) j) := by
  let f := fun a => U (read a)
  let a := fun t => liftBits (xs t)
  obtain ⟨Q,c,u⟩ := cost f z a (by intro i; simpa [f,a,read_lift] using h i)
  have fwd : Can (fun _ => True) Q 0 (B.pts.map (batchOut E a)) := by
    constructor
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact u _
  have t := c.prepend fwd
  rw [Nat.zero_add] at t
  obtain ⟨V,e,p⟩ := simulate t (U := U) (fun _ h => h)
  refine ⟨V,e,fun j => ?_⟩
  have q := p _ (List.mem_map.mpr ⟨j,B.full j,rfl⟩)
  have eq : read (batchOut E a j) = fun i => E.enc (fun t => xs t i) j := by
    funext i
    change E.enc (fun t => read (liftBits (xs t)) i) j = _
    simp [read_lift]
  rwa [eq] at q

def available (U : Bank) (ids : Row) (x : Bits) := ∃ y, U y ∧ clamp ids y = x

theorem available.mono {x : Bits} (h : available U ids x) (c : Build U V n) :
    available V ids x := by
  obtain ⟨y,a,e⟩ := h
  exact ⟨y,c.keep y a,e⟩

theorem products (js : List Column) (a : ∀ j ∈ js, U j.a ∧ U j.b) (ids) :
    ∃ V, Build U V js.length ∧ ∀ j ∈ js, available V ids (mc ids j) := by
  induction js generalizing U with
  | nil => exact ⟨_,.nil _,by simp⟩
  | cons j js ih =>
    let W := save U (gate Bool.and j.a j.b)
    obtain ⟨V,c,h⟩ := ih (U := W) (fun t ht =>
      ⟨.inl (a t (by simp [ht])).1,.inl (a t (by simp [ht])).2⟩)
    refine ⟨V,.next Bool.and (a j (by simp)).1 (a j (by simp)).2 c,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|e
    · refine ⟨_,c.keep _ (.inr rfl),?_⟩
      funext i
      simp only [clamp,gate,mc,ma,mb]
      cases one ids i <;> simp
    exact h _ e

end Audit.Sampling
