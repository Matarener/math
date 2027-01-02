import MCSPAudit.WSSplit
namespace Audit.C8.WS
open RR Inner F512 Classical
variable {β R : Type}

/-- Parameter D is the degree over the rational base, not a level number. -/
def lengthAt (D : Nat) := 511*D-1
def degreeAt (D : Nat) := 14*lengthAt D/283

theorem scale_estimate (D n g : Nat) (p : 1 ≤ n) (big : 30*n+300 ≤ D)
    (b : 465*g ≤ 11753*D+465) :
    17*degreeAt D < lengthAt D ∧ n ≤ 9*(degreeAt D+1-g) ∧
    n ≤ 45*lengthAt D ∧ 45*lengthAt D ≤ 283*(lengthAt D-17*degreeAt D) := by
  unfold degreeAt lengthAt
  omega

theorem direct {A : Pointed β R} {D n : Nat} {w : List Nat}
    (p : 1 ≤ n) (big : 30*n+300 ≤ D)
    (s : Split A (degreeAt D) w) (width : w.length = D)
    (budget : 465*w.sum ≤ 12218*D) :
    n ≤ 9*(degreeAt D+1-gaps A (degreeAt D)) := by
  have h := split_gaps s (by omega)
  exact (scale_estimate D n _ p big (by omega :
    465*gaps A (degreeAt D) ≤ 11753*D+465)).2.1

structure Levels (F : Family) (D : Nat → Nat) : Prop where
  base : D 0 = 1
  jump : ∀ i, D (i+1) ≤ 256*D i
  unbounded : ∀ n, ∃ i, n ≤ D i
  size : ∀ i, (F.points i).pts.length = lengthAt (D i)

theorem select_degree {F D} (h : Levels F D) {n : Nat} (p : 1 ≤ n) :
    ∃ i, 30*n+300 ≤ D i ∧ D i ≤ 84480*n := by
  obtain ⟨i,b,m⟩ := Guards.minimum (h.unbounded (30*n+300))
  refine ⟨i,b,?_⟩
  cases i with
  | zero => rw [h.base]; omega
  | succ i =>
    have q : D i < 30*n+300 := Nat.lt_of_not_ge (fun e => by have := m i e; omega)
    have := h.jump i
    omega

theorem growth_supply {F D} (h : Levels F D)
    (gap : ∀ i, 330 ≤ D i →
      465*gaps (F.data i) (degreeAt (D i)) ≤ 11753*D i+465) :
    Supply F (45*511*84480) 283 := by
  intro n p
  obtain ⟨i,b,u⟩ := select_degree h p
  obtain ⟨x,y,z,r⟩ := scale_estimate (D i) n _ p b (gap i (by omega))
  refine ⟨i,degreeAt (D i),?_⟩
  rw [h.size]
  exact ⟨x,y,z,by unfold lengthAt; omega,r⟩

theorem split_supply {F D} (h : Levels F D)
    (cert : ∀ i, 330 ≤ D i → ∃ w : List Nat, w.length = D i ∧ 465*w.sum ≤ 12218*D i ∧
      Nonempty (Split (F.data i) (degreeAt (D i)) w)) :
    Supply F (45*511*84480) 283 := by
  apply growth_supply h
  intro i p
  obtain ⟨w,u,b,⟨s⟩⟩ := cert i p
  have t := split_gaps s (by omega)
  omega

theorem genus_supply {F D} (h : Levels F D) (g : Nat → Nat)
    (late : ∀ i, Late (F.data i) (g i))
    (bound : ∀ i, 330 ≤ D i → 465*g i ≤ 11753*D i+465) :
    Supply F (45*511*84480) 283 := by
  apply growth_supply h
  intro i p
  have t := (late_iff _ _).mp (late i) (degreeAt (D i))
  have := bound i p
  omega

end Audit.C8.WS
