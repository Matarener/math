import MCSPAudit.RRRate
namespace Audit.C8.RR
open Inner F512 Classical Spec Spec.Test
variable {P g : Nat → Nat} {d₀ : Nat}

/-- The improved estimate also works from the original binary AG interface. -/
theorem linear283 (s : Asymptotic P g d₀) (ag : Proposition15 P g) :
    ∃ K, LinearLength K 283 := by
  obtain ⟨C,h⟩ := choose_level s
  refine ⟨45*C,?_⟩
  intro n p
  obtain ⟨i,w,u,r⟩ := h n p
  let L := P i-1
  let a := 14*L/283
  have e : L+1 = P i := by unfold L; omega
  obtain ⟨b,c,l,q⟩ := constants283 L (g i) n p w (by rw [e]; exact r)
  have room : g i ≤ a := by unfold a; omega
  obtain ⟨β,B,T,len,sp,dim,dist⟩ := ag i a room b
  have smaller : Dim T n := by
    obtain ⟨ws,nd,sub,m⟩ := dim
    exact ⟨ws,nd,sub,Nat.le_trans (Nat.pow_le_pow_right (by decide) c) m⟩
  obtain ⟨E,v⟩ := systematic sp smaller
  change B.pts.length = 45*L at len
  refine ⟨β,B,E,L-17*a,by omega,?_,by unfold a; omega,?_,?_,apart_sub dist ?_⟩
  · rw [len,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ u
  · omega
  · rw [len]; exact q
  · rintro _ ⟨x,rfl⟩; exact v x

/-- This rules out 282 only for the numerical guarantee L-17a when
the genus-to-evaluation-length ratio is at least 23/465. -/
theorem arithmetic_limit {L a g : Nat} (p : 0 < L) (r : 23*L ≤ 465*g)
    (fit : g ≤ a) : 282*(L-17*a) < 45*L := by omega

theorem improved (s : Asymptotic P g d₀) (c : Curves P g) :
    ∃ K : Nat, ∀ m h : Nat, 1 ≤ m → 1 ≤ h →
    ∃ (β : Type) (B : Grid β) (E : Code (Fin m) β) (d s : Nat),
      Fast m h K 283 B E d ∧ Cost E s ∧ s^h ≤ (2*h*(2*K)^h)^h*m^(h+1) ∧
      ∀ (v : Fin m → Column) (ids : Row) (inputs Ω : List Bits),
        Ready ids inputs (finGrid m) v → SampleSpace Ω ids (columns B E v) inputs →
        Data Ω ids (columns B E v) d ∧
        Spectrum Ω ids (noise ids (columns B E v)) (48*(d:Int)) ∧
        ∀ u : Packing.Signal, let ns := noise ids (columns B E v)
          3*mass ns*(mass Ω^2-energy ids (coef Ω u)) ≤
          4*(283^h : Nat)*(mass ns*mass Ω^2+2*mass Ω*corr Ω ns u) := by
  obtain ⟨K,u⟩ := linear283 s (binary c)
  refine ⟨K,?_⟩
  intro m h pm ph
  obtain ⟨β,B,E,d,f⟩ := fast u pm ph
  obtain ⟨k,t,b⟩ := fast_bound f
  exact ⟨β,B,E,d,k,f,t,b,fun _ _ _ _ a q =>
    ⟨from_code a f.apart f.pos f.le q,coupling f a q,spectral_gap f a q⟩⟩
end Audit.C8.RR
