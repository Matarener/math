import MCSPAudit.WSSample
namespace Audit.C8.Projection
open Spec Spec.Test Repair Cut Guards Classical
variable {α β F : Type} {ids : Row} {v : α → Column} {inputs : List Bits}
  {E : Code α β} {B : Grid β} {js : List Column} {Ω : List Bits} {r : Nat}

open Packing
variable {K : Arithmetic F} {X : Nat → F}

/-- Only the individual coordinate bits have to be supplied by the
auxiliary circuit. Linear readouts follow by XOR. -/
theorem power_readouts {ι : Type} (coords : F → Vec ι) (l : List ι)
    (expansion : ∀ c, ∃ u, ∀ x, K.read c x = C8.dot l u (coords x))
    (available : ∀ t, t < r → ∀ j, Built ids js inputs
      (fun i => one ids i && coords (pow K (X i) t) j)) :
    ∀ t, t < r → ∀ c, Built ids js inputs
      (signal K ids c (fun i => pow K (X i) t)) := by
  intro t h c
  obtain ⟨u,e⟩ := expansion c
  let xs := fun j i => one ids i && coords (pow K (X i) t) j
  have w := built_dot u xs l (available t h)
  have eq : signal K ids c (fun i => pow K (X i) t) =
      (fun i => C8.dot l u (fun j => xs j i)) := by
    funext i
    simp only [signal,xs,e]
    cases one ids i
    · simp only [Bool.false_and]
      clear w e expansion
      induction l with
      | nil => rfl
      | cons j l ih => simp [C8.dot,ih.symm]
    · simp
  rwa [eq]

variable {m h J M d : Nat} {enc : Code (Fin m) β} {pairs : Fin m → Column}

/-- Derived uniformity and all small projections feed the repair inequality. -/
theorem repair_from_powers {base : Bits} {A : List Bits} {o : Program.Wire} {p : List Program.Op}
    {P : Row} {R b : Nat} (f : Fast m h J M B enc d)
    (a : C8.Ready ids inputs (finGrid m) pairs)
    (taps : ∀ x ∈ inputs, ∃ i, ma ids (pairs i) = x)
    (built : ∀ t, t < r → ∀ c, Built ids ((finGrid m).pts.map pairs) inputs
      (signal K ids c (fun i => pow K (X i) t)))
    (inj : ∀ i ∈ ids, ∀ j ∈ ids, X i = X j → i = j)
    (coset : Coset Ω ids (columns B enc pairs) base)
    (nd : ids.Nodup)
    (addr : ∀ z : Signal, ∃ i ∈ ids, ∀ x ∈ inputs, z x = x i)
    (chars : ∃ rest, Table Ω (basis ids rest) ∧ ∀ f ∈ rest, Linear f)
    (live : Sample Ω A o p ids P R b) (ne : ids ≠ []) (big : 6 ≤ r) :
    let τ := slack p.length ids.length (lossK p.length ids.length P.length R b)
    ∃ w : Repair.Guesses, (∀ j, (w j).src ∈ ids) ∧
      (total Ω (Repair.U o p w) : Int) ≤ 26 * ((M^h:Nat):Int)*mass Ω * τ := by
  obtain ⟨rest,t,lin⟩ := chars
  obtain ⟨u,pr⟩ := from_powers (finGrid m) taps built inj coset t.nd
  exact repair_cost f a ⟨u,coset_pos coset,nd,addr,coset_span coset,
    coset_closed coset,rest,t,lin⟩ live ne pr big
end Audit.C8.Projection
