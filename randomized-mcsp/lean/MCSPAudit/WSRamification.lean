import MCSPAudit.WSMain
namespace Audit.C8.WS
open RR

/-- For a rational base place the two entries are e*f and delta*f,
with residue degree f already included in both. -/
abbrev Fibre := List (Nat × Nat)
def degreeSum (v : Fibre) := (v.map Prod.fst).sum
def diffSum (v : Fibre) := (v.map Prod.snd).sum

theorem aggregate {p q : Nat} (v : Fibre)
    (b : ∀ z ∈ v, p*z.2 ≤ q*z.1) : p*diffSum v ≤ q*degreeSum v := by
  induction v with
  | nil => simp [degreeSum,diffSum]
  | cons z v ih =>
    have u := b z (by simp)
    have t := ih (fun x h => b x (List.mem_cons_of_mem z h))
    change p*(z.2+diffSum v) ≤ q*(z.1+degreeSum v)
    rw [Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add u t

structure LocalData (D g : Nat) where
  zero : Fibre
  inf : Fibre
  atZero : degreeSum zero = D
  atInf : degreeSum inf = D
  boundZero : ∀ z ∈ zero, 15*z.2 ≤ 526*z.1
  boundInf : ∀ z ∈ inf, 31*z.2 ≤ 542*z.1
  hurwitz : 2*g+2*D = 2+diffSum zero+diffSum inf

theorem genus_from_local {D g : Nat} (t : LocalData D g) :
    465*g ≤ 11753*D+465 := by
  have a := aggregate _ t.boundZero
  have b := aggregate _ t.boundInf
  rw [t.atZero] at a
  rw [t.atInf] at b
  have := t.hurwitz
  omega

theorem levels_from_steps {F : Family} {D : Nat → Nat}
    (base : D 0 = 1) (step : ∀ i, D i < D (i+1) ∧ D (i+1) ≤ 256*D i)
    (size : ∀ i, (F.points i).pts.length = lengthAt (D i)) :
    Levels F D := by
  refine ⟨base,fun i => (step i).2,?_,size⟩
  intro n
  refine ⟨n,?_⟩
  induction n with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (step i).1)

theorem from_ramification {F D} (h : Levels F D) (g : Nat → Nat)
    (many : ∀ i, Audit.OnePoint.Many (InL (F.data i)) (g i))
    (data : ∀ i, 330 ≤ D i → LocalData (D i) (g i)) :
    Supply F (45*511*84480) 283 :=
  from_library_data h g many (fun i hi => genus_from_local (data i hi))

end Audit.C8.WS
