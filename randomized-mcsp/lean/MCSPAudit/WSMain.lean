import MCSPAudit.WSEnd
import MCSPAudit.WSShared
namespace Audit.C8.WS
open RR Inner F512 Classical

theorem from_many {β R : Type} (A : Pointed β R) {g}
    (h : Audit.OnePoint.Many (InL A) g) : ∀ a, gaps A a ≤ g :=
  (late_iff A g).mp h

theorem from_library_data {F D} (h : Levels F D) (g : Nat → Nat)
    (many : ∀ i, Audit.OnePoint.Many (InL (F.data i)) (g i))
    (bound : ∀ i, 330 ≤ D i → 465*g i ≤ 11753*D i+465) :
    Supply F (45*511*84480) 283 :=
  genus_supply h g many bound
end Audit.C8.WS

namespace Audit.C8.Projection
open Spec Spec.Test Repair Cut Guards Classical Packing RR WS
/-- End-to-end conditional statement. The encoder is chosen before
the auxiliary address data, the sample and the tested circuit. -/
theorem level_to_repair {T D} (levels : Levels T D) (g : Nat → Nat)
    (many : ∀ i, Audit.OnePoint.Many (InL (T.data i)) (g i))
    (bound : ∀ i, 330 ≤ D i → 465*g i ≤ 11753*D i+465)
    {m h : Nat} (pm : 1 ≤ m) (ph : 1 ≤ h) :
    ∃ (β : Type) (B : Grid β) (enc : Code (Fin m) β) (d s : Nat),
    Fast m h (45*511*84480) 283 B enc d ∧ Cost enc s ∧
    s^h ≤ (2*h*(2*(45*511*84480))^h)^h*m^(h+1) ∧
    ∀ {F : Type} {K : Arithmetic F} {X : Nat → F} {ids : Row}
    {pairs : Fin m → Column} {inputs Ω : List Bits} {r : Nat}
    {base : Bits} {A : List Bits} {o : Program.Wire} {p : List Program.Op}
    {P : Row} {R b : Nat},
    C8.Ready ids inputs (finGrid m) pairs →
    (∀ x ∈ inputs, ∃ i, ma ids (pairs i) = x) →
    (∀ t, t < r → ∀ c, Built ids ((finGrid m).pts.map pairs) inputs
      (signal K ids c (fun i => pow K (X i) t))) →
    (∀ i ∈ ids, ∀ j ∈ ids, X i = X j → i = j) →
    Coset Ω ids (columns B enc pairs) base →
    ids.Nodup →
    (∀ z : Signal, ∃ i ∈ ids, ∀ x ∈ inputs, z x = x i) →
    (∃ rest, Table Ω (basis ids rest) ∧ ∀ f ∈ rest, Linear f) →
    Sample Ω A o p ids P R b → ids ≠ [] → 6 ≤ r →
    let τ := slack p.length ids.length (lossK p.length ids.length P.length R b)
    ∃ w : Repair.Guesses, (∀ j, (w j).src ∈ ids) ∧
      (total Ω (Repair.U o p w) : Int) ≤ 26 * ((283^h:Nat):Int)*mass Ω * τ := by
  obtain ⟨β,B,enc,d,f⟩ := fast (supply_linear (from_library_data levels g many bound)) pm ph
  obtain ⟨s,c,q⟩ := fast_bound f
  refine ⟨β,B,enc,d,s,f,c,q,?_⟩
  intro F K X ids pairs inputs Ω r base A o p P R b a taps built inj coset nd addr chars live ne big
  exact repair_from_powers f a taps built inj coset nd addr chars live ne big
end Audit.C8.Projection
