import MCSPAudit.ISpace
import MCSPAudit.IPolicy
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

/-- This stronger rank condition concerns all actual query replies.
In particular a copy of a raw input need not agree on two XOR witnesses. -/
def AllRank (U : Domain) (W : Nat) (B : List Signal) : Prog → Env → Prop
  | [],_ => True
  | .bin g::p,s => AllRank U W B p (advance s (.bin g))
  | .ask q::p,s => (Span U B (signal s (.ask q)) ∧ q.args.length ≤ W) ∧
      AllRank U W B p (advance s (.ask q))

structure Pool (U : Domain) (h B P : List Signal) : Prop where
  nd : P.Nodup
  sub : P ⊆ cube B
  known : ∀ f ∈ P, ∀ x y, U x → U y → (∀ a ∈ h, a x = a y) → f x = f y

variable {U : Domain} {h B P : List Signal} {f : Signal}

theorem Pool.weaken (a : Pool U h B P) (f : Signal) : Pool U (f::h) B P :=
  ⟨a.nd,a.sub,fun g hg x y hx hy eq => a.known g hg x y hx hy
    (fun z hz => eq z (List.mem_cons_of_mem _ hz))⟩

theorem double (a : Pool U h B P) (new : Amb U h f) (span : Span U B f) :
    ∃ Q, Pool U (f::h) B Q ∧ Q.length = P.length*2 := by
  obtain ⟨l,s,b,k⟩ := span
  let z := parityOf l
  have mem : z ∈ cube B := cube_sub s
  have inj (u v : Signal) (e : combine z u = combine z v) : u = v := by
    funext i
    have t := congrFun e i
    cases c : z i <;> simpa [combine,c] using t
  refine ⟨P ++ P.map (combine z),⟨List.nodup_append.mpr
    ⟨a.nd,C8.map_nd a.nd _ inj,?_⟩,?_,?_⟩,by simp [Nat.mul_two]⟩
  · intro u hu v hv e
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
    obtain ⟨x,y,hx,hy,past,ne⟩ := new
    have q := a.known u hu x y hx hy past
    have d := a.known g hg x y hx hy past
    rw [e,combine,combine,d] at q
    apply ne
    rw [k x hx,k y hy]
    change (z x ^^ b) = (z y ^^ b)
    cases c : g y <;> simp [c] at q <;> rw [q]
  · intro g hg
    rcases List.mem_append.mp hg with p|p
    · exact a.sub p
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp p
    exact cube_closed mem (a.sub hu)
  · intro g hg x y hx hy eq
    have r := (a.weaken f).known
    rcases List.mem_append.mp hg with p|p
    · exact r g p x y hx hy eq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp p
    have e := eq f List.mem_cons_self
    rw [k x hx,k y hy] at e
    have q : z x = z y := by cases b <;> simpa [z] using e
    rw [combine,combine,q,r u hu x y hx hy eq]

end Audit.IR
