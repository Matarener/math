import MCSPAudit.RRIntrinsic
namespace Audit.C8.RR
open Inner F512 Classical Spec Spec.Test

/-- At a single degree a the code dimension only sees gaps through a,
even though the product bound uses degree 17a. -/
theorem one_degree {β R : Type} (A : Pointed β R) (B : Grid β) {n a : Nat}
    (short : 17*a < B.pts.length) (room : n ≤ 9*(a+1-gaps A a)) :
    ∃ (δ : Type) (T : Grid δ) (E : Code (Fin n) δ),
      T.pts.length = 45*B.pts.length ∧
      Apart T.pts (image E) (B.pts.length-17*a) := by
  let D := layers A B _ (Nat.le_refl _)
  have dim := binary_dim (ev_many A B (Nat.le_refl _) (n := a) (by omega))
  obtain ⟨l,d,m,c⟩ := dim
  have enough : Dim (Inner.binary (evaluated A a)) n :=
    ⟨l,d,m,Nat.le_trans (Nat.pow_le_pow_right (by decide) room) c⟩
  obtain ⟨E,u⟩ := systematic (binary_space (ev_space A a)) enough
  have dist := binary_distance (C := D.L a) field_decoder B _ (D.space (17*a))
    (fun _ _ x y t => layers_polar D x y t) (D.roots (17*a) short)
  refine ⟨_,cross B (finGrid 45),E,?_,apart_sub dist ?_⟩
  · rw [cross_size,show (finGrid 45).pts.length = 45 from List.length_finRange,Nat.mul_comm]
  · rintro _ ⟨x,rfl⟩; exact u x

/-- Level and degree can depend on n. No bound on the total genus is required. -/
def Supply (F : Family) (K M : Nat) :=
  ∀ n : Nat, 1 ≤ n → ∃ i a : Nat, let L := (F.points i).pts.length
    17*a < L ∧ n ≤ 9*(a+1-gaps (F.data i) a) ∧ n ≤ 45*L ∧
    45*L ≤ K*n ∧ 45*L ≤ M*(L-17*a)

theorem supply_linear {F K M} (s : Supply F K M) : LinearLength K M := by
  intro n p
  obtain ⟨i,a,h,b,l,u,r⟩ := s n p
  obtain ⟨δ,T,E,size,dist⟩ := one_degree (F.data i) (F.points i) h b
  refine ⟨δ,T,E,_,?_,?_,?_,?_,?_,dist⟩ <;> omega

noncomputable def localGaps (F : Family) (i : Nat) :=
  gaps (F.data i) ((F.points i).pts.length/18)

theorem local_le (F : Family) (i : Nat) : localGaps F i ≤ defect F i :=
  gap_mono _ (by omega)

theorem tower_supply (F : Family) {d₀ : Nat}
    (t : Tower (points F) (localGaps F) d₀) :
    Supply F (45*(points F 0+20*d₀)) 810 := by
  intro n p
  obtain ⟨i,lo,hi⟩ := first_level t n p
  obtain ⟨_,b,c,e,_,_,q⟩ := estimates _ _ _ (t.start i) (t.ratio i) lo
  exact ⟨i,(F.points i).pts.length/18,b,c,e,by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hi,q⟩

theorem local_spectrum {F K M} (s : Supply F K M) :
    ∀ m h : Nat, 1 ≤ m → 1 ≤ h →
    ∃ (β : Type) (B : Grid β) (E : Code (Fin m) β) (d s : Nat),
      Fast m h K M B E d ∧ Cost E s ∧ s^h ≤ (2*h*(2*K)^h)^h*m^(h+1) ∧
      ∀ (v : Fin m → Column) (ids : Row) (inputs Ω : List Bits),
        Ready ids inputs (finGrid m) v → SampleSpace Ω ids (columns B E v) inputs →
        Data Ω ids (columns B E v) d ∧
        Spectrum Ω ids (noise ids (columns B E v)) (48*(d:Int)) ∧
        ∀ u : Packing.Signal, let ns := noise ids (columns B E v)
          3*mass ns*(mass Ω^2-energy ids (coef Ω u)) ≤
          4*(M^h : Nat)*(mass ns*mass Ω^2+2*mass Ω*corr Ω ns u) := by
  intro m h pm ph
  obtain ⟨β,B,E,d,f⟩ := fast (supply_linear s) pm ph
  obtain ⟨k,c,b⟩ := fast_bound f
  exact ⟨β,B,E,d,k,f,c,b,fun _ _ _ _ a q =>
    ⟨from_code a f.apart f.pos f.le q,coupling f a q,spectral_gap f a q⟩⟩
end Audit.C8.RR
