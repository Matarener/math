import MCSPAudit.SAPlan
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

/-- At E k means that the event E costs at most k units of one-input
error. For a probability law take Pr[E] ≤ k*δ. The event need only
cover the support to have full mass. -/
structure ErrorLaw (support : Seed → Prop) (At : (Seed → Prop) → Nat → Prop)
    (limit : Nat) : Prop where
  empty : At (fun _ => False) 0
  union : ∀ E F a b, At E a → At F b → At (fun c => E c ∨ F c) (a+b)
  proper : ∀ E k, k ≤ limit → At E k → ¬ ∀ c, support c → E c

theorem union_all {At : (Seed → Prop) → Nat → Prop} {support limit}
    (law : ErrorLaw support At limit) {ts : List Bits}
    (err : ∀ x ∈ ts, At (fun c => eval c x ≠ truth x) 1) :
    At (fun c => ∃ x ∈ ts, eval c x ≠ truth x) ts.length := by
  induction ts with
  | nil => simpa using law.empty
  | cons x xs ih =>
    have z := law.union _ _ _ _ (err x List.mem_cons_self)
      (ih (fun t ht => err t (List.mem_cons_of_mem _ ht)))
    have eq : (fun c => ∃ y ∈ x::xs, eval c y ≠ truth y) =
        (fun c => eval c x ≠ truth x ∨ ∃ y ∈ xs, eval c y ≠ truth y) := by
      funext c; simp
    rw [eq,List.length_cons,Nat.add_comm]
    exact z

theorem law_freeze {At : (Seed → Prop) → Nat → Prop} {support}
    {inputs tests : List Bits} {js : List Column} {s w d : Nat}
    (t : Plan ids inputs s R r b A tests) (draw : Draws Ω ids inputs js s w d)
    (pos : 0 < w) (hr : 2 ≤ r)
    (law : ErrorLaw support At (testBound ids.length inputs.length s R r))
    (err : ∀ x, supported ids x → At (fun c => eval c x ≠ mcsp ids inputs s x) 1) :
    ∃ c, support c ∧ Frozen Ω A ids R r b w c := by
  have z := union_all (truth := mcsp ids inputs s) (ts := tests) law
    (fun x hx => err _ (t.validTests x hx))
  apply byContradiction
  intro bad
  apply law.proper _ _ t.size z
  intro c hc
  apply byContradiction
  intro h
  exact bad ⟨c,hc,freeze t draw pos hr (fun x hx => byContradiction (fun q => h ⟨x,hx,q⟩))⟩

noncomputable def atMost (seeds : List Seed) (m : Nat) (E : Seed → Prop) (k : Nat) :=
  seeds.countP (fun c => decide (E c)) ≤ k*m

theorem empirical {seeds : List Seed} {limit m : Nat} (h : limit*m < seeds.length) :
    ErrorLaw (fun c => c ∈ seeds) (atMost seeds m) limit := by
  constructor
  · simp [atMost]
  · intro E F a b x y
    unfold atMost
    rw [Nat.add_mul]
    refine Nat.le_trans (Guards.count_le _ _ _ ?_) (Nat.le_trans
      (count_or seeds (fun c => decide (E c)) (fun c => decide (F c))) (Nat.add_le_add x y))
    intro c _ h
    simpa using h
  · intro E k le z all
    unfold atMost at z
    rw [List.countP_eq_length_filter,List.filter_eq_self.mpr
      (fun c hc => decide_eq_true (all c hc))] at z
    have := Nat.mul_le_mul_right m le
    omega

end Audit.Sampling
