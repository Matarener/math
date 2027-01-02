import MCSPAudit.Expand
namespace Audit.Spec

def variance (t : List Nat) (a : Nat → Int) :=
  2*((energy t a)^2 - sm t (fun i => a i^4))

theorem growth (t : List Nat) (a : Nat → Int) (i : Nat) :
    energy (i::t) a = a i^2+energy t a ∧
    variance (i::t) a = variance t a + 4*a i^2*energy t a := by
  simp only [variance,energy,sc]; grind

theorem epos (t : List Nat) (a : Nat → Int) : 0 ≤ energy t a :=
  nn _ (fun i _ => sq (a i))

theorem vbound (t : List Nat) (a : Nat → Int) : variance t a ≤ 2*(energy t a)^2 := by
  have h : 0 ≤ sm t (fun i => a i^4) := nn _ (fun i _ => by rw [show a i^4 = (a i^2)^2 by grind]; exact sq _)
  unfold variance; omega

theorem algebra6 (m d v u : Int) (hm : 0 ≤ m) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hv : v ≤ 2*d^2) :
    m*u^3 + 15*u^2*(m*d) + 15*u*(m*(d^2+v)) + m*(d^3+7*d*v)
    ≤ m*((u+d)^3+7*(u+d)*(v+4*u*d)) := by
  have h := Int.mul_le_mul_of_nonneg_left hv hu
  have hh := Int.mul_nonneg (sq u) hd
  have p : u^3 + 15*u^2*d + 15*u*(d^2+v) + (d^3+7*d*v)
      ≤ (u+d)^3+7*(u+d)*(v+4*u*d) := by grind
  have := Int.mul_le_mul_of_nonneg_left p hm
  grind

theorem moments {Ω ids} (h : Six Ω ids) (a : Nat → Int) (t : List Nat)
    (sub : t ⊆ ids) (nd : t.Nodup) :
    let d := energy t a
    let v := variance t a
    mom Ω t a 2 = mass Ω*d ∧ mom Ω t a 4 = mass Ω*(d^2+v) ∧
    mom Ω t a 6 ≤ mass Ω*(d^3+7*d*v) := by
  induction t with
  | nil =>
    have zz (k : Nat) (e : 0 < k) : mom Ω [] a k = 0 := by
      simp [mom,lin,Int.zero_pow (by omega : k ≠ 0),konst]
    simp [zz 2 (by decide),zz 4 (by decide),zz 6 (by decide),variance,energy]
  | cons i t ih =>
    obtain ⟨hi,st⟩ := List.cons_subset.mp sub
    obtain ⟨ne,nt⟩ := List.nodup_cons.mp nd
    obtain ⟨e2,e4,e6⟩ := ih st nt
    obtain ⟨en,va⟩ := growth t a i
    dsimp only
    rw [expand2 h hi t st ne,expand4 h hi t st ne,expand6 h hi t st ne,en,va,e2,e4]
    refine ⟨by grind,by grind,?_⟩
    have q := algebra6 (mass Ω) (energy t a) (variance t a) (a i^2)
      (by unfold mass; omega) (epos t a) (sq _) (vbound t a)
    grind

end Audit.Spec
