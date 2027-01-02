import MCSPAudit.OTrim
import MCSPAudit.SAFinite
namespace Audit.O11
open Program Cut Packing Repair

open X7 (Checks Short single_short choose_seed supported)
open Guards (Uniform)
open Spec.Test (Column Data)
open Sampling (mcsp Plan Draws domain testBound)
open Classical
abbrev Coin := Wire × Prog
def runCoin (c : Coin) := eval c.1 c.2
def trimmed (c : Coin) := clean c.1 c.2

theorem freeze {Ω A tests : List Bits} {truth : Signal} {ids P : Row}
    {js : List Column} {D : Int} {R b B r : Nat} {o : Wire} {p : Prog}
    (checks : Checks A tests truth ids P R r) (nd : ids.Nodup)
    (sub : Ω ⊆ A) (cap : A.length < 2^(b+1))
    (dom : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i, x i ≠ y i → i ∈ ids)
    (d : Data Ω ids js D) (pr : Spec.projects Ω ids (2*B+1)) (hr : 2 ≤ r)
    (livet : live o p) (same : ∀ x ∈ tests, eval o p x = truth x) :
    Ω.filter (eval o p) = Ω ∧ Uniform (Ω.filter (eval o p)) ∧
    Good Ω A o p ids P R b ∧
    ∀ v, Short ids r v → ∃ x, eval o p (add x v) ≠ eval o p x := by
  have witness (v) (hv : Short ids r v) : ∃ x, eval o p (add x v) ≠ eval o p x := by
    obtain ⟨x,hx,ha,e⟩ := checks.change v hv
    exact ⟨x,by rwa [same _ ha,same _ hx]⟩
  have used : ∀ i ∈ ids, i ∈ usesIn o p := by
    intro i hi
    obtain ⟨x,e⟩ := witness _ (single_short nd hi hr)
    apply byContradiction
    intro h
    apply e
    apply depends
    intro j hj
    have ne : i ≠ j := fun e => h (e ▸ hj)
    simp only [add,unitMask,beq_eq_false_iff_ne.mpr ne,Bool.xor_false]
  have accept (x) (hx : x ∈ Ω) : eval o p x = true :=
    (same x (checks.yes x (sub hx)).1).trans (checks.yes x (sub hx)).2
  have near : ShortLocal A ids P R (fun x => eval o p x = true) := by
    constructor
    intro a ha y l ep fix ok
    apply byContradiction
    intro out
    obtain ⟨hy,e⟩ := checks.nearby a ha y l ep fix out
    rw [same _ hy,e] at ok; contradiction
  have fair := balanced_of_rich Ω ids d.uniform (by
    intro i hi
    have full := pr [i] (by simp [hi]) (by simp)
    obtain ⟨x,hx,p⟩ := full (fun _ => false)
    obtain ⟨y,hy,q⟩ := full (fun _ => true)
    exact ⟨x,hx,y,hy,by rw [← p _ List.mem_cons_self,← q _ List.mem_cons_self]; simp⟩)
  obtain ⟨x,hx,_⟩ := pr [] (by simp) (by simp) zero

  have eq := List.filter_eq_self.mpr accept
  exact ⟨eq,by rw [eq]; exact d.uniform,
    ⟨List.length_pos_of_mem hx,livet,nd,used,dom,fair,sub,accept,near,cap⟩,witness⟩

theorem select {Ω A tests inputs : List Bits} {ids : Row}
    {js : List Column} {d R b B r s e : Nat}
    (plan : Plan ids inputs s R r b A tests) (draw : Draws Ω ids inputs js s (2*B+1) d)
    (hr : 2 ≤ r) (seeds : List Coin)
    (small : testBound ids.length inputs.length s R r * e < seeds.length)
    (err : ∀ x, supported ids x → seeds.countP (fun c => runCoin c x != mcsp ids inputs s x) ≤ e) :
    ∃ c ∈ seeds, Ω.filter (runCoin c) = Ω ∧ Uniform (Ω.filter (runCoin c)) ∧
      Good Ω A c.1 (trimmed c) ids [] R b ∧
      ∀ v, Short ids r v → ∃ x, eval c.1 (trimmed c) (add x v) ≠ eval c.1 (trimmed c) x := by
  obtain ⟨c,hc,pass⟩ := choose_seed seeds tests (fun c x => runCoin c x != mcsp ids inputs s x)
    e (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right e plan.size) small)
    (fun x hx => err x (plan.validTests x hx))
  have eq : eval c.1 (trimmed c) = runCoin c := funext (clean_spec _ _).2.2.2
  obtain ⟨a,u,y,v⟩ := freeze plan.checks draw.space.nd
    (fun x hx => (plan.exactYes x).mpr (draw.support x hx)) plan.cap
    (domain draw.coset) draw.data draw.proj hr (show live c.1 (trimmed c) from (clean_spec _ _).1)
    (fun x hx => by rw [eq]; simpa using pass x hx)
  rw [eq] at a u
  exact ⟨c,hc,a,u,y,v⟩

end Audit.O11
