import MCSPAudit.OForest
namespace Audit.O11
open Program Cut Packing Repair
def initial11 (o : Wire) (p : Prog) (w : Guesses) := growForest o w p 0 0 id
def prepared11 (o : Wire) (p : Prog) (w : Guesses) (B : Nat) :=
  splitAll B (initial11 o p w)

noncomputable def emitForest (o : Wire) (p : Prog) (w : Guesses) (B : Nat) (x : Bits) :=
  forest x (prepared11 o p w B)

theorem size_cuts11 (o : Wire) (p : Prog) (w : Guesses) {B : Nat} (pos : 0 < B) :
    Bounded B (prepared11 o p w B) ∧
    B*((prepared11 o p w B).length - (initial11 o p w).length) ≤ S p := by
  have h := split_spec pos (initial11 o p w)
  have n : (inventory (initial11 o p w)).length = S p := by
    rw [initial11,(perm o w p 0 0 id).length_eq]
    have e := congrArg List.length (numbers (ordinary p) 0)
    simpa using e
  have b := h.budget
  rw [n] at b
  refine ⟨h.small,?_⟩
  rw [Nat.mul_sub,prepared11]
  omega

theorem physical11 (o : Wire) (p : Prog) (w : Guesses) {B : Nat} (pos : 0 < B) (x : Bits) :
    Exact (ordinary p) (emitForest o p w B x) (traceIds x (prepared11 o p w B)) := by
  have h := forest_spec x (prepared11 o p w B)
  have q := (split_spec pos (initial11 o p w)).perm
  exact exact_of_trace (ordinary p) _ _ h.2 (h.1.trans (q.trans (perm o w p 0 0 id)))

theorem preserve11 (o : Wire) (p : Prog) (w : Guesses) {B : Nat} (pos : 0 < B)
    (x y : Bits) (h : ∀ part ∈ emitForest o p w B x, part.holds x y) :
    eval o p y = eval o p x := by
  have s := split_spec pos (initial11 o p w)
  have a := s.self x (O11.self o w p 0 0 id x)
  exact O11.sound o w p 0 0 id x y (s.recover x y (glue x y _ a h))

noncomputable def reduced11 (o : Wire) (p : Prog) (w : Guesses) (B : Nat) (x : Bits) :=
  prune x (emitForest o p w B x)

theorem physical_reduced11 (o : Wire) (p : Prog) (w : Guesses) {B : Nat}
    (pos : 0 < B) (x : Bits) :
    Forest.cost (reduced11 o p w B x) + ands (ordinary p) ≤ S p := by
  have h := (physical11 o p w pos x).total
  have := cheaper x (emitForest o p w B x)
  unfold reduced11 S
  omega

theorem glue_reduced11 (o : Wire) (p : Prog) (w : Guesses) {B : Nat}
    (pos : 0 < B) (x : Bits) (ha : eval o p x = true) (y : Bits)
    (h : ∀ a ∈ reduced11 o p w B x, a.holds x y) : eval o p y = true :=
  (preserve11 o p w pos x y (restore x y _ h)).trans ha

/-- The earlier Section 6 per-anchor theorem, specialized to the generated
forest. Neither a physical11 budget nor a gluing statement is assumed. -/
theorem anchored11 (o : Wire) (p : Prog) (w : Guesses) {B : Nat} (pos : 0 < B)
    (A : List Bits) (ids : List Nat) (b : Nat)
    (correct : Local A ids (fun x => eval o p x = true))
    (cap : A.length ≤ 2^b) (nd : ids.Nodup) (x : Bits) (hx : x ∈ A)
    (ha : eval o p x = true) (R : Reducer) :
    2*ids.length + ands (ordinary p) ≤ S p + 2*b +
      3*Forest.comparisons (reduced11 o p w B x) +
      22*Forest.marks (reduced11 o p w B x) +
      2*Forest.extra (reduced11 o p w B x) R x := by
  have := sharperAnchor A ids _ b correct cap nd x hx (reduced11 o p w B x) R
    (glue_reduced11 o p w pos x ha)
  have := physical_reduced11 o p w pos x
  omega

end Audit.O11
