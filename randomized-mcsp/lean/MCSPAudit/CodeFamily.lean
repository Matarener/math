import MCSPAudit.CodeTower
namespace Audit.C8
variable {m h K M : Nat} {β : Type}

structure Fast (m h K M : Nat) (B : Grid β) (E : Code (Fin m) β) (d : Nat) : Prop where
  size : B.pts.length ≤ (2*K)^h*m
  pos : 0 < d
  le : d ≤ B.pts.length
  relative : B.pts.length ≤ M^h*d
  apart : Apart B.pts (image E) d
  circuit : ∃ n : Nat, 1 ≤ n ∧ m ≤ n^h ∧ (n-1)^h < m ∧
    Cost E (h*n*B.pts.length)

theorem fast (family : LinearLength K M) (pm : 1 ≤ m) (ph : 1 ≤ h) :
    ∃ (β : Type) (B : Grid β) (E : Code (Fin m) β) (d : Nat), Fast m h K M B E d := by
  obtain ⟨n,pn,a,b,c⟩ := rounding m h pm ph
  obtain ⟨γ,C,F,k,l,r,p,t,u,v⟩ := family n pn
  obtain ⟨δ,T,G,sz,dist,cost⟩ := array F C v l ph a
  refine ⟨δ,T,G,k^h,?_,Nat.pow_pos p,?_,?_,dist,n,pn,a,b,?_⟩
  · rw [sz]
    have e := Nat.pow_le_pow_left r h
    rw [Nat.mul_pow] at e
    rw [Nat.mul_pow,Nat.mul_comm (2^h),Nat.mul_assoc]
    exact Nat.le_trans e (Nat.mul_le_mul_left _ c)
  · rw [sz]; exact Nat.pow_le_pow_left t h
  · rw [sz,← Nat.mul_pow]; exact Nat.pow_le_pow_left u h
  · rw [sz]; exact cost

theorem section_eight {P g d₀} (t : Tower P g d₀) (ag : Proposition15 P g)
    (pm : 1 ≤ m) (ph : 1 ≤ h) :
    ∃ (β : Type) (B : Grid β) (E : Code (Fin m) β) (d : Nat),
      Fast m h (45*(P 0+20*d₀)) 810 B E d :=
  fast (base_family t ag) pm ph

theorem fast_bound {B : Grid β} {E : Code (Fin m) β} {d : Nat} (f : Fast m h K M B E d)
    :
    ∃ s : Nat, Cost E s ∧ s^h ≤ (2*h*(2*K)^h)^h*m^(h+1) := by
  obtain ⟨n,_,_,lo,c⟩ := f.circuit
  have q : n^h ≤ 2^h*m := by
    by_cases e : n = 1
    · have p : 1 ≤ m := by omega
      rw [e,Nat.one_pow]
      have w : 1 ≤ 2^h := Nat.pow_pos (by decide)
      exact Nat.le_trans p (by simpa using Nat.mul_le_mul_right m w)
    have a := Nat.pow_le_pow_left (show n ≤ 2*(n-1) by omega) h
    rw [Nat.mul_pow] at a
    exact Nat.le_trans a (Nat.mul_le_mul_left _ (by omega))
  refine ⟨_,c,?_⟩
  have k := Nat.pow_le_pow_left f.size h
  rw [Nat.mul_pow] at k
  rw [Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ q) k)
  rw [Nat.mul_pow (2*h) ((2*K)^h),Nat.mul_pow 2 h,Nat.pow_succ m]
  exact Nat.le_of_eq (by ac_rfl)
end Audit.C8
