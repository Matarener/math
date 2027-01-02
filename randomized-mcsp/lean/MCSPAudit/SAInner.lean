import MCSPAudit.SATable
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

abbrev Bank := Bits → Prop
def save (U : Bank) (v : Bits) : Bank := fun x => U x ∨ x = v
def gate (g : Bool → Bool → Bool) (a b : Bits) : Bits := fun i => g (a i) (b i)
def initial (inputs : List Bits) : Bank :=
  fun x => x = zero ∨ x = (fun _ => true) ∨ ∃ a ∈ inputs, x = a ∨ x = (fun i => !(a i))

/-- Ordered fan-in-two circuit, with fan-out and all binary truth tables.
Input signs and constants are free. Internal signs can be put in the
consumer truth tables. No gate is needed to reuse an available function. -/
inductive Build : Bank → Bank → Nat → Prop
  | nil (U) : Build U U 0
  | next {U V k a b} (g : Bool → Bool → Bool) : U a → U b →
      Build (save U (gate g a b)) V k → Build U V (k+1)
  | pad {U V k} : Build U V k → Build U V (k+1)

variable {U V W : Bank} {k s : Nat} {inputs : List Bits}
theorem Build.keep (p : Build U V k) : ∀ x, U x → V x := by
  induction p with
  | nil => exact fun _ h => h
  | next _ _ _ _ ih => exact fun x h => ih x (.inl h)
  | pad _ ih => exact ih

theorem Build.chain (p : Build U V k) (q : Build V W s) : Build U W (s+k) := by
  induction p with
  | nil => exact q
  | next g a b _ ih => exact .next g a b (ih q)
  | pad _ ih => exact .pad (ih q)

theorem Build.extend (p : Build U V k) (le : k ≤ s) : Build U V s := by
  have h (d : Nat) : Build U V (k+d) := by
    induction d with
    | zero => exact p
    | succ _ ih => exact .pad ih
  simpa [Nat.add_sub_of_le le] using h (s-k)

def reindex (ids : Row) (f : Nat → Nat) (U W : Bank) :=
  ∀ x, U x → ∃ y, W y ∧ ∀ i ∈ ids, x (f i) = y i

theorem Build.move (p : Build U V k) (f : Nat → Nat) (h : reindex ids f U W) :
    ∃ Q, Build W Q k ∧ reindex ids f V Q := by
  induction p generalizing W with
  | nil => exact ⟨W,.nil W,h⟩
  | @next U V k a b g ha hb _ ih =>
    obtain ⟨c,hc,ec⟩ := h a ha
    obtain ⟨d,hd,ed⟩ := h b hb
    obtain ⟨Q,t,e⟩ := ih (W := save W (gate g c d)) (by
      rintro x (u|rfl)
      · obtain ⟨y,hy,eq⟩ := h x u
        exact ⟨y,.inl hy,eq⟩
      · exact ⟨_,.inr rfl,fun i hi => by simp [gate,ec i hi,ed i hi]⟩)
    exact ⟨Q,.next g hc hd t,e⟩
  | pad _ ih =>
    obtain ⟨Q,t,e⟩ := ih h
    exact ⟨Q,.pad t,e⟩

def clamp (ids : Row) (x : Bits) : Bits := fun i => one ids i && x i
def Yes (ids : Row) (inputs : List Bits) (s : Nat) (x : Bits) :=
  ∃ V, Build (initial inputs) V s ∧ ∃ y, V y ∧ clamp ids y = x
noncomputable def mcsp (ids : Row) (inputs : List Bits) (s : Nat) : Signal :=
  fun x => decide (Yes ids inputs s x)

theorem mcsp_zero (ids inputs s) : mcsp ids inputs s zero = true := by
  apply decide_eq_true
  exact ⟨_,(Build.nil _).extend (Nat.zero_le s),zero,.inl rfl,by funext i; simp [clamp,zero]⟩

theorem all_positive (nd : ids.Nodup) (inputs : List Bits) (s : Nat) :
    ∃ A : List Bits, A.Nodup ∧ ∀ x, x ∈ A ↔ mcsp ids inputs s x = true := by
  obtain ⟨l,_,h⟩ := enumeration nd
  apply unique_list l
  intro x hx
  obtain ⟨_,_,y,_,rfl⟩ := of_decide_eq_true hx
  exact (h _).mpr (fun i b => by simpa [clamp,one] using (Bool.and_eq_true _ _).mp b |>.1)

structure Addresses (ids : Row) (inputs : List Bits) : Prop where
  nd : ids.Nodup
  full : ∀ z : Signal, ∃ i ∈ ids, ∀ x ∈ inputs, z x = x i
  sep : ∀ i ∈ ids, ∀ j ∈ ids, (∀ x ∈ inputs, x i = x j) → i = j


end Audit.Sampling
