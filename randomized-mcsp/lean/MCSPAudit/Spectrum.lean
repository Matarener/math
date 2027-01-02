import MCSPAudit.Fourier
namespace Audit.Spec
open Packing Program

/-- n = number of noise maps, gamma = gap / (2*n).
Only character eigenvalues enter this certificate. -/
structure Spectrum (Ω : List Bits) (ids : List Nat) (ns : Noise) (gap : Int) : Prop where
  positive : 0 < mass ns
  gap_pos : 0 < gap
  perm : ∀ u ∈ ns, (Ω.map u).Perm Ω
  rows : ∃ rest : List Signal, Table Ω (basis ids rest) ∧
    ∃ v : Signal → Int,
      (∀ c ∈ basis ids rest, eigen Ω ns c (v c)) ∧
      (∀ i ∈ ids, 2*v (raw i) + mass ns = 0) ∧
      (∀ c ∈ rest, gap ≤ 2*v c + mass ns)

variable {Ω : List Bits} {ids : List Nat} {ns : Noise} {gap : Int}
theorem closed (h : Spectrum Ω ids ns gap) {u} (hu : u ∈ ns) {x} (hx : x ∈ Ω) :
    u x ∈ Ω := (h.perm u hu).mem_iff.mp (List.mem_map_of_mem hx)

theorem split_energy (ids : List Nat) (rest : List Signal) (Ω : List Bits) (f : Signal) :
    sm (basis ids rest) (fun c => dot Ω f c ^ 2) =
    energy ids (coef Ω f) + sm rest (fun c => dot Ω f c ^ 2) := by
  rw [basis,sapp,smap]; rfl

theorem spectral (h : Spectrum Ω ids ns gap) (f : Signal) :
    gap*(mass Ω^2-energy ids (coef Ω f)) ≤
      mass ns*mass Ω^2 + 2*mass Ω*corr Ω ns f := by
  obtain ⟨rest,t,v,e,z,b⟩ := h.rows
  have d := diagonal t ns (fun _ hu _ hx => closed h hu hx) v e f
  have p := parseval t f
  have q : sm (basis ids rest) (fun c => (2*v c+mass ns)*dot Ω f c^2) =
      2*(mass Ω*corr Ω ns f) + mass ns*mass Ω^2 := by
    simp only [Int.add_mul,Int.mul_assoc,sa,sl,p,d]
  have zero : sm (ids.map raw) (fun c => (2*v c+mass ns)*dot Ω f c^2) = 0 := by
    rw [smap,seq _ (g := fun _ => 0) (by intro i hi; simp [z i hi]),konst,Int.mul_zero]
  rw [basis,sapp,zero,Int.zero_add] at q
  rw [split_energy] at p
  have u := sle rest (fun c hc => Int.mul_le_mul_of_nonneg_right (b c hc) (sq (dot Ω f c)))
  rw [sl,q] at u
  rw [show mass Ω^2-energy ids (coef Ω f) = sm rest (fun c => dot Ω f c ^ 2) by omega]
  grind

theorem coordinate (h : Spectrum Ω ids ns gap) (i : Nat) (hi : i ∈ ids) :
    2*corr Ω ns (raw i) + mass ns*mass Ω = 0 := by
  obtain ⟨rest,_,v,e,z,_⟩ := h.rows
  have a := e (raw i) (List.mem_append_left _ (List.mem_map_of_mem hi))
  have q : corr Ω ns (raw i) = mass Ω*v (raw i) := by
    unfold corr joint
    rw [seq Ω (g := fun _ => v (raw i)) (by
      intro x hx
      rw [sl,a x hx,Int.mul_left_comm,sprod,Int.mul_one]),konst]
  rw [q]
  have := congrArg (fun k => k * mass Ω) (z i hi)
  grind

def cost (Ω : List Bits) (ns : Noise) (f : Signal) :=
  joint Ω ns (fun x y => (diff (f x) (f y) : Int))

theorem corr_cost (Ω : List Bits) (ns : Noise) (f : Signal) :
    corr Ω ns f = mass Ω*mass ns - 2*cost Ω ns f := by
  unfold corr cost joint
  simp only [sdiff,ss,konst,sl,Int.mul_one]

theorem input_cost (h : Spectrum Ω ids ns gap) (i : Nat) (hi : i ∈ ids) :
    4*cost Ω ns (raw i) = 3*mass Ω*mass ns := by
  have t := coordinate h i hi
  rw [corr_cost] at t
  grind

theorem local_repair (h : Spectrum Ω ids ns gap) (six : Six Ω ids) (nd : ids.Nodup)
    (pos : 0 < mass Ω) (ne : ids ≠ []) (f : Signal) :
    ∃ w : Wire, w.src ∈ ids ∧ 2*gap*mistakes Ω f w ≤
      13*(3*mass Ω*mass ns - 4*cost Ω ns f) := by
  obtain ⟨w,hw,err⟩ := literal six nd pos ne f
  have t := spectral h f
  rw [corr_cost] at t
  have l := Int.mul_le_mul_of_nonneg_left err (Int.le_of_lt h.gap_pos)
  refine ⟨w,hw,Int.le_of_mul_le_mul_left ?_ pos⟩
  grind
end Audit.Spec
