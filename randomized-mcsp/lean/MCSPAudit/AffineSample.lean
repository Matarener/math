import MCSPAudit.TestNoise
namespace Audit.Spec
open Packing Program Repair Cut Guards
def projects (Ω : List Bits) (ids : List Nat) (r : Nat) :=
  ∀ js : List Nat, js ⊆ ids → js.length ≤ r → Full Ω js

theorem mon_same {x y : Bits} {js} (e : EqOn x y js) : mon js x = mon js y := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [mon,mon,ih (fun j hj => e j (List.mem_cons_of_mem _ hj))]
    unfold z
    rw [e i List.mem_cons_self]

theorem six_of_full {Ω ids r} (hu : Uniform Ω) (pr : projects Ω ids r) (big : 6 ≤ r) :
    Six Ω ids := by
  intro i hi js sj ne le
  have full := pr (i::js) (List.cons_subset.mpr ⟨hi,sj⟩) (by simp; omega)
  obtain ⟨a,ha,ea⟩ := full (fun _ => false)
  obtain ⟨b,hb,eb⟩ := full (fun j => i == j)
  have q := sperm (hu a ha b hb) (fun x => z i x * mon js x)
  have flip (x : Bits) : z i (shift a b x) = -z i x := by
    have va : a i = false := (ea i List.mem_cons_self).symm
    have vb : b i = true := by simpa using (eb i List.mem_cons_self).symm
    simp [z,shift,va,vb,sign]; cases x i <;> decide
  have same (x : Bits) : mon js (shift a b x) = mon js x := by
    apply mon_same
    intro j hj
    have e : i ≠ j := fun h => ne (h.symm ▸ hj)
    have va := (ea j (List.mem_cons_of_mem _ hj)).symm
    have vb := (eb j (List.mem_cons_of_mem _ hj)).symm
    simp only [shift,va,vb,beq_eq_false_iff_ne.mpr e,Bool.xor_false]
  rw [smap,seq Ω (g := fun x => (-1)*(z i x * mon js x)) (by
    intro x _
    rw [flip,same]; grind),sl] at q
  omega

namespace Test
/-- Finite input data that precede the Section 9 spectral argument. -/
structure Data (Ω : List Bits) (ids : List Nat) (js : List Column) (D : Int) : Prop where
  uniform : Uniform Ω
  reach : ∀ j ∈ js, ∀ p ∈ draws, ∃ x ∈ Ω, move ids j p x ∈ Ω
  pos : 0 < D
  le : D ≤ mass js
  characters : ∃ rest, Table Ω (basis ids rest) ∧ (∀ f ∈ rest, Linear f) ∧
    ∀ f ∈ rest, f (one ids) = true → D ≤ bad ids js f

variable {Ω A : List Bits} {ids P : List Nat} {js : List Column} {D : Int}
  {o : Wire} {p : List Op} {R b : Nat}

theorem test_spectrum (d : Data Ω ids js D) : Spectrum Ω ids (noise ids js) (48*D) := by
  obtain ⟨rest,t,lin,dist⟩ := d.characters
  exact spectrum_of_tests d.uniform d.reach rest t lin D d.pos d.le dist

theorem test_errors (s : Sample Ω A o p ids P R b) (d : Data Ω ids js D)
    (ne : ids ≠ []) {r : Nat} (pr : projects Ω ids r) (big : 6 ≤ r) :
    let k := lossK p.length ids.length P.length R b
    let τ := slack p.length ids.length k
    ∃ w : Guesses, (∀ j, (w j).src ∈ ids) ∧
      D*(total Ω (U o p w) : Int) ≤ 26*mass Ω*mass js*τ := by
  obtain ⟨w,hw,_,q⟩ := weighted_errors s (test_spectrum d) (six_of_full d.uniform pr big) ne
  rw [noise_size] at q
  refine ⟨w,hw,?_⟩
  dsimp only
  grind

theorem section_six (s : Sample Ω A o p ids P R b) (d : Data Ω ids js D)
    (ne : ids ≠ []) {B : Nat} (big : 3 ≤ B) (pr : projects Ω ids (2*B+1))
    (rad : 2 ≤ R)
    (addresses_ok : ∀ w : Guesses, (∀ j, (w j).src ∈ ids) →
      (prepared o p (advice w) B).flatMap addresses ⊆ ids) :
    let k := lossK p.length ids.length P.length R b
    let τ := slack p.length ids.length k
    ∃ w : Guesses, (∀ j, (w j).src ∈ ids) ∧
      D*(total Ω (U o p w) : Int) ≤ 26*mass Ω*mass js*τ ∧
      D*(7*(Ω.length*ands p : Nat) + 16*(Ω.length*ids.length : Nat)) ≤
        8*(D*(Ω.length*p.length + 2*(Ω.length*P.length + Ω.length*columnBits A.length b)
              + 3*Ω.length + 25*(Ω.length*H o p w B) + 44*(Ω.length*τ) : Nat) +
              6188*mass Ω*mass js*τ) := by
  obtain ⟨w,hw,u⟩ := test_errors s d ne pr (by omega)
  have hp : Projections Ω (prepared o p (advice w) B) B :=
    fun t ht le => pr t (List.Subset.trans ht (addresses_ok w hw)) le
  have a := combined s rad w B (by omega) d.uniform hp
  have v := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr a) (Int.le_of_lt d.pos)
  refine ⟨w,hw,u,?_⟩
  dsimp only
  simp only [Int.natCast_add,Int.natCast_mul] at v ⊢
  grind

end Test
end Audit.Spec
