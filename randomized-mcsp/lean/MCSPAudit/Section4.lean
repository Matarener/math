import MCSPAudit.AdviceCost
namespace Audit.Spec
open Packing Program Repair Cut Guards

variable {Ω A : List Bits} {ids P : List Nat} {ns : Noise} {gap : Int}
  {o : Wire} {p : List Op} {R b : Nat}

theorem coupled_lower (s : Sample Ω A o p ids P R b) (h : Spectrum Ω ids ns gap)
    (six : Six Ω ids) (ne : ids ≠ []) :
    let k := lossK p.length ids.length P.length R b
    3*mass Ω*mass ns*(count o p : Int) - 4*charge Ω ns o p id ≤
      mass Ω*mass ns*(3*((p.length : Int)+1-2*mass ids)+4*k) := by
  obtain ⟨r,len,low⟩ := D_lower s
  have u := sle Ω (fun x hx => sle ns (fun v hv =>
    Int.ofNat_le.mpr (low x hx (v x) (closed h hv hx))))
  simp only [Int.natCast_add,sa,konst] at u
  have q := raw_bound h six s.nd (mass_pos s.pos) ne r
  have e := balanced_cost h
  unfold joint at q e
  unfold charge joint
  simp only [id_eq]
  have l : (p.length : Int)+1 = mass ids + mass r + count o p := by unfold mass; omega
  rw [l]
  grind

/-- One fixed choice on the entire program. With gamma = gap/(2*|ns|)
the second inequality is E U ≤ 39*tau/(4*gamma). -/
theorem weighted_errors (s : Sample Ω A o p ids P R b) (h : Spectrum Ω ids ns gap)
    (six : Six Ω ids) (ne : ids ≠ []) :
    let k := lossK p.length ids.length P.length R b
    let τ := slack p.length ids.length k
    ∃ w : Guesses, (∀ j, (w j).src ∈ ids) ∧
      2*gap*(total Ω (U o p w) : Int) ≤ 13*mass Ω*mass ns*(3*(τ : Int)-2*k) ∧
      2*gap*(total Ω (U o p w) : Int) ≤ 39*mass Ω*mass ns*τ := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil ids ne
  obtain ⟨w,ok,_,q⟩ := fixed_advice h six s.nd (mass_pos s.pos) ne o p id 0
    (fun _ => ⟨i,false⟩) (fun _ => hi)
  let k := lossK p.length ids.length P.length R b
  let τ := slack p.length ids.length k
  have sign := (expectation s).1
  have e : (τ : Int) = (p.length : Int)+1+2*k-2*mass ids := by
    unfold τ slack mass k; omega
  have t := coupled_lower s h six ne
  have kpos : 0 ≤ mass Ω*mass ns*k := Int.mul_nonneg
    (Int.le_of_lt (Int.mul_pos (mass_pos s.pos) h.positive)) (by omega)
  change 2*gap*(total Ω (U o p w) : Int) ≤ _ at q
  refine ⟨w,ok,?_⟩
  dsimp only
  rw [e]
  unfold k at kpos
  grind

/-- Section 5 with its numerical error budget, on the very same advice. -/
theorem repairs (s : Sample Ω A o p ids P R b) (h : Spectrum Ω ids ns gap)
    (six : Six Ω ids) (ne : ids ≠ []) (hu : Uniform Ω) {B : Nat} (pos : 0 < B)
    (cover : ∀ w : Guesses, (∀ j, (w j).src ∈ ids) →
      Projections Ω (prepared o p (advice w) B) B) :
    let k := lossK p.length ids.length P.length R b
    let τ := slack p.length ids.length k
    ∃ w : Guesses, (∀ j, (w j).src ∈ ids) ∧
      2*gap*(total Ω (U o p w) : Int) ≤ 39*mass Ω*mass ns*τ ∧
      (∀ x, M o p w B x ≤ H o p w B + J o p w B + 2*U o p w x) ∧
      total Ω (C o p w B) ≤ Ω.length*(H o p w B + 1) + 6*total Ω (U o p w) ∧
      Ω.length * J o p w B ≤ 2*(Ω.length*τ) + 8*total Ω (U o p w) := by
  obtain ⟨w,ok,_,t⟩ := weighted_errors s h six ne
  exact ⟨w,ok,t,three hu s.pos o p w s.live pos (cover w ok) _ (expectation s).2⟩

end Audit.Spec
