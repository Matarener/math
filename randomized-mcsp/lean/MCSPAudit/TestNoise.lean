import MCSPAudit.LocalTest
namespace Audit.Spec.Test
open Program Packing Guards

def move (ids : List Nat) (j : Column) (p : Draw) (x : Bits) := add x (mask ids j p)
def noise (ids : List Nat) (js : List Column) : Noise :=
  js.flatMap (fun j => draws.map (move ids j))
def defect (ids : List Nat) (j : Column) (f : Signal) : Int :=
  if f (mc ids j) = (f (ma ids j) && f (mb ids j)) then 0 else 1
def bad (ids : List Nat) (js : List Column) (f : Signal) :=
  sm js (fun j => defect ids j f)
def value (ids : List Nat) (js : List Column) (f : Signal) :=
  sm js (fun j => blockSum (f (one ids)) (f (ma ids j)) (f (mb ids j)) (f (mc ids j)))

theorem noise_size (ids : List Nat) (js : List Column) : mass (noise ids js) = 64*mass js := by
  have d : draws.length = 64 := by decide
  unfold noise mass
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,d,List.length_cons]
    omega

theorem eigen_test (Ω : List Bits) (ids : List Nat) (js : List Column) (f : Signal)
    (h : Linear f) : eigen Ω (noise ids js) f (value ids js f) := by
  intro x _
  unfold value noise
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.flatMap_cons,sapp,sc,smap,ih,Int.add_mul]
    congr 1
    rw [blockSum,← sr]
    apply seq
    intro p _
    simp only [move]
    rw [h x _, action ids j p f h]
    generalize poly _ _ _ _ _ = b
    cases f x <;> cases b <;> decide

theorem on_input (ids : List Nat) (js : List Column) (i : Nat) (hi : i ∈ ids) :
    2*value ids js (raw i) + mass (noise ids js) = 0 := by
  have e : value ids js (raw i) = mass js * (-32) := by
    unfold value
    rw [seq js (g := fun _ => -32) (by
      intro j _
      simp [local_spectrum,raw,one,hi,mc,ma,mb]),konst]
  rw [e,noise_size]; grind

theorem odd_spectrum (ids : List Nat) (js : List Column) (f : Signal) (odd : f (one ids) = true) :
    2*value ids js f + mass (noise ids js) = 48*bad ids js f := by
  have e : value ids js f = sm js (fun j => -32+24*defect ids j f) := by
    apply seq
    intro j _
    simp only [defect,local_spectrum,odd,if_true]
    split <;> decide
  rw [e,noise_size,sa,konst,sl,bad]
  grind

theorem even_spectrum (ids : List Nat) (js : List Column) (f : Signal) (even : f (one ids) = false) :
    0 ≤ value ids js f := by
  apply nn
  intro j _
  simp only [local_spectrum,even,Bool.false_eq_true,if_false]
  split <;> decide

/-- Membership at one anchor, plus affine uniformity, gives uniform marginals. -/
theorem preserves_sample {Ω : List Bits} (hu : Uniform Ω) (ids : List Nat) (js : List Column)
    (reach : ∀ j ∈ js, ∀ p ∈ draws, ∃ x ∈ Ω, move ids j p x ∈ Ω) :
    ∀ u ∈ noise ids js, (Ω.map u).Perm Ω := by
  intro u hu'
  obtain ⟨j,hj,m⟩ := List.mem_flatMap.mp hu'
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
  obtain ⟨x,hx,hy⟩ := reach j hj p hp
  have e : shift x (move ids j p x) = move ids j p := by
    funext y i
    simp only [shift,move,add]
    cases x i <;> cases y i <;> cases mask ids j p i <;> decide
  rw [← e]
  exact hu x hx _ hy

/-- D is the absolute minimum number of failed multiplication tests
for a non-coordinate odd character. The resulting gamma is 3D/(8L). -/
theorem spectrum_of_tests {Ω : List Bits} {ids : List Nat} {js : List Column}
    (hu : Uniform Ω) (reach : ∀ j ∈ js, ∀ p ∈ draws, ∃ x ∈ Ω, move ids j p x ∈ Ω)
    (rest : List Signal) (t : Table Ω (basis ids rest))
    (lin : ∀ f ∈ rest, Linear f) (D : Int) (pos : 0 < D) (le : D ≤ mass js)
    (distance : ∀ f ∈ rest, f (one ids) = true → D ≤ bad ids js f) :
    Spectrum Ω ids (noise ids js) (48*D) := by
  refine ⟨by rw [noise_size]; omega,by omega,preserves_sample hu ids js reach,
    rest,t,value ids js,?_,on_input ids js,?_⟩
  · intro f hf
    apply eigen_test
    rcases List.mem_append.mp hf with e|e
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
      exact fun _ _ => rfl
    · exact lin _ e
  · intro f hf
    cases e : f (one ids)
    · have := even_spectrum ids js f e
      rw [noise_size]; omega
    · rw [odd_spectrum ids js f e]
      have := distance f hf e
      omega
end Audit.Spec.Test
