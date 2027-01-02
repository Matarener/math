import MCSPAudit.CodeEnd
namespace Audit.C8
open Packing X7
variable {α β : Type} {E : Code α β} {s : Nat}

theorem two_encoders (e : Cost E s) {P : Pool} (p : P blank) (x y : α → Signal)
    (a : Holds P x) (b : Holds P y) :
    ∃ W, Run P W (2*s) ∧ Holds W (batchOut E x) ∧ Holds W (batchOut E y) := by
  obtain ⟨Q,t,k⟩ := e P p x a
  obtain ⟨W,u,r⟩ := e Q (t.keep _ p) y (fun i => t.keep _ (b i))
  rw [Nat.two_mul]
  exact ⟨W,t.thenRun u,fun i => u.keep _ (k i),r⟩

theorem pair_circuit (e : Cost E s) (B : Grid β) (ids : Row)
    (x y : α → Signal) (a : Holds (Base ids) x) (b : Holds (Base ids) y) :
    Circuit ids (2*s) (B.pts.map (batchOut E x) ++ B.pts.map (batchOut E y)) := by
  obtain ⟨W,t,u,r⟩ := two_encoders e (.inl rfl) x y a b
  rw [← Nat.zero_add (2*s)]
  apply t.prepend
  apply Can.done
  intro f hf
  rcases List.mem_append.mp hf with l|l
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp l; exact u j
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp l; exact r j

/-- For rational eta=p/q, any h with q <= h*p suffices. -/
theorem rational_budget {p q h m C : Nat}
    (bound : s^h ≤ C^h*m^(h+1)) (pm : 1 ≤ m) (ph : 1 ≤ h) (ratio : q ≤ h*p) :
    (2*s)^q ≤ (2*C)^q*m^(q+p) := by
  have u : (s^q)^h ≤ (C^q*m^(q+p))^h := by
    have t := Nat.pow_le_pow_left bound q
    rw [← Nat.pow_mul,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at t
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm q h]
    apply Nat.le_trans t
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right pm
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm q h,Nat.mul_comm p h]
    omega
  have v : s^q ≤ C^q*m^(q+p) := by
    apply Nat.le_of_not_gt
    exact fun z => Nat.not_lt_of_ge u (Nat.pow_lt_pow_left z (by omega))
  rw [Nat.mul_pow,Nat.mul_pow, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ v
end Audit.C8
