import MCSPAudit.Normalize

namespace Audit.Cut
open Guards Program Classical

noncomputable def retained (x : Bits) (ts : Grove) :=
  ts.filter (fun a => needed x (emit x a))

theorem retained_spec (x : Bits) (ts : Grove) :
    forest x (retained x ts) = prune x (forest x ts) ∧
    (traceIds x (retained x ts)).Sublist (traceIds x ts) := by
  induction ts with
  | nil => exact ⟨rfl,.slnil⟩
  | cons t ts ih =>
    have a := ih.1
    have b := ih.2
    cases e : needed x (emit x t) <;>
      simp only [forest,retained,prune,traceIds,List.filter_cons,List.map_cons,e,
        Bool.false_eq_true,if_false,if_true,List.flatMap_cons] at *
    · exact ⟨a,b.trans (List.sublist_append_right ..)⟩
    · exact ⟨by rw [a],b.append_left _⟩

/-- Physical IDs after erasing identity comparisons are an actual sublist
of the previous trace. The erasure cannot introduce copies. -/
theorem after_erasure (o : Wire) (p : List Op) (adv : Advice) {B : Nat} (pos : 0 < B)
    (x : Bits) :
    let ts := prepared o p adv B
    let saved := traceIds x (retained x ts)
    saved.Sublist (traceIds x ts) ∧ (saved.map Prod.fst).Nodup ∧
      saved.map Prod.snd = layout (reduced o p adv B x) := by
  let ts := prepared o p adv B
  have h := retained_spec x ts
  have e := (forest_spec x (retained x ts)).2
  rw [h.1] at e
  exact ⟨h.2,(h.2.map Prod.fst).nodup (physical o p adv pos x).unique,e⟩

/-- Direct substitution into the existing finite reduction. Neither
the forest, the book, the routing, the XOR budget nor the gluing theorem
is an external input. The remaining analytic and XOR hypotheses are explicit. -/
theorem fromProgram (Ω A : List Bits) (ids : List Nat)
    (o : Wire) (prog : List Op) (short : Bits → Prop) (d : Bits)
    (adv : Advice) (B : Nat) (u : Bits → Nat) (zs : List Pair)
    (L : Bits → Bits → Nat) (N p b H originalCount τ G : Nat)
    (pos : 0 < Ω.length) (hu : Uniform Ω) (sub : Ω ⊆ A)
    (correct : Local A ids (fun x => run o prog x = true))
    (cap : A.length ≤ 2^b) (nd : ids.Nodup) (size : N ≤ ids.length + p)
    (cutSize : 0 < B) (accept : ∀ x ∈ Ω, run o prog x = true)
    (realize : Realizes Ω (prepared o prog adv B) B)
    (repair : RepairData Ω (reduced o prog adv B) u H zs.length originalCount)
    (hi : ∀ z ∈ zs, Independent Ω [z.1,z.2])
    (losses : 2*pairSum Ω L ≤ Ω.length*(Ω.length*τ))
    (spoil : ∀ x ∈ Ω, ∀ y ∈ Ω, tests zs x y ≤ L x y + 2*u x + 2*u y)
    (witness : ∀ v, short v → ∃ x, run o prog (add x v) ≠ run o prog x)
    (xorLemma : (∀ v, short v → ¬ Kernel o prog v) →
      8*(Ω.length*N) + G ≤ 4*(Ω.length*xors prog) + 9*(Ω.length*(ports o prog d).length)) :
    280*(Ω.length*N) + 7*G ≤ 140*(Ω.length*prog.length) +
      112*(2*(Ω.length*p + Ω.length*b) + 3*Ω.length + 25*(Ω.length*H) +
      44*(Ω.length*τ) + 423*total Ω u) + 63*Ω.length :=
  finiteReduction Ω A ids o prog short d (reduced o prog adv B) (pool (prepared o prog adv B))
    u zs L N p b H originalCount τ G pos hu sub correct cap nd size
    (fun x hx => glue_reduced o prog adv cutSize x (accept x hx))
    (fun x _ => physical_reduced o prog adv cutSize x)
    (Nat.le_of_eq (slot_count o prog adv cutSize))
    (rich_pool _ _ _ (size_cuts o prog adv cutSize).1 realize)
    (fun x _ => reduced_route o prog adv cutSize x)
    repair hi losses spoil witness xorLemma

namespace Examples
def gate (dst l r : Nat) (k : Bool) : Op := ⟨dst,⟨l,false⟩,⟨r,false⟩,k,false⟩
def outWire : Wire := ⟨4,false⟩
def noGuess : Advice := fun _ => none
def diamond : List Op := [gate 2 0 1 false, gate 3 2 1 true, gate 4 2 3 false]
def overwrite : List Op := [gate 2 0 1 false, gate 2 2 2 true, gate 4 2 1 false]

/-- The shared XOR occurs once. The second use is a reference. -/
theorem shared_xor :
    (inventory (initial outWire diamond noGuess)).map Prod.fst = [0,2,1] ∧
    (initial outWire diamond noGuess).length = 2 ∧
    (prepared outWire diamond noGuess 1).length = 3 := by decide

/-- Old register 2 is read twice before it is overwritten by the AND. -/
theorem same_register :
    (inventory (initial outWire overwrite noGuess)).map Prod.fst = [0,2,1] ∧
    (initial outWire overwrite noGuess).length = 2 := by decide

/-- Ignoring multiplicity during inlining already fails on two operations. -/
theorem unsafe_inlining :
    let a := single 0 (gate 2 0 1 false)
    let b := single 1 (gate 4 2 2 true)
    ((Raw.fill 2 a b).tags.map Prod.fst) = [1,0,0] ∧
    (inventory (initial outWire [gate 2 0 1 false, gate 4 2 2 true] noGuess)).map Prod.fst =
      [0,1] := by decide
end Examples
end Audit.Cut
