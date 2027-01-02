import MCSPAudit.ISupport
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

/-- Earlier computed answers and ordinary gate results remain available
even if the source overwrites the register. Only the first new class pays. -/
def Old (U : Domain) (s : Env) (seen : List Signal) (f : Signal) :=
  Alias U s f ∨ (∃ a ∈ seen, Same U f a) ∨ Same U f (fun _ => false)

def Schedule (U : Domain) (D : Nat) (C : List Signal) :
    Prog → Env → List Signal → Prop
  | [],_,_ => True
  | .bin g::p,s,seen => Schedule U D C p (advance s (.bin g)) (signal s (.bin g)::seen)
  | .ask q::p,s,seen =>
    let f := signal s (.ask q)
    (Old U s seen f ∨ ((∃ a ∈ C, Same U f a) ∧ Narrow U D s f)) ∧
    Schedule U D C p (advance s (.ask q)) (f::seen)

structure State (U : Domain) (l : Row) (v s : Env) (seen : List Signal) : Prop where
  regs : Models U l v s
  saved : ∀ f ∈ seen, Have U l v f
  zero : Have U l v (fun _ => false)

variable {U : Domain} {l : Row} {v s : Env} {seen C : List Signal} {f : Signal}
theorem recall (a : State U l v s seen) (h : Old U s seen f) : Have U l v f := by
  rcases h with ⟨i,e⟩|⟨g,hg,e⟩|e
  · exact (a.regs i).flip e
  · exact (a.saved _ hg).flip e
  · exact a.zero.flip e

theorem update {m w} (a : State U l v s seen) (e : Ext U l m v w)
    {g : Inst} (h : Have U m w (signal s g)) :
    State U m w (advance s g) (signal s g :: seen) := by
  refine ⟨IR.replace a.regs e h,?_,e _ a.zero⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact h
  · exact e _ (a.saved t ht)

theorem emit (a : State U l v s seen) (g t : Inst)
    (fresh : t.dst ∉ l) (same : ∀ x, U x → signal v t x = signal s g x) :
    State U (t.dst::l) (advance v t) (advance s g) (signal s g :: seen) := by
  obtain ⟨e,h⟩ := extend (U := U) (v := v) t fresh
  apply update a e
  exact h.flip ⟨false,by intro x hx; simp [same x hx]⟩

theorem prepend {o : Wire} {p : Prog} {g : Inst} (args : g.args ⊆ l)
    (h : usesIn o p ⊆ g.dst::l) : usesIn o (g::p) ⊆ l := by
  intro i hi
  rcases List.mem_append.mp hi with m|m
  · exact args m
  · obtain ⟨u,n⟩ := List.mem_filter.mp m
    rcases List.mem_cons.mp (h u) with rfl|s
    · simp at n
    · exact s

theorem lift_cover {D p} (h : Covers U D C p s) :
    Schedule U D C p s seen := by
  induction p generalizing s seen with
  | nil => trivial
  | cons g p ih =>
    cases g with
    | bin g => exact ih h
    | ask q => exact ⟨h.1.imp_left (fun a => Or.inl a),ih h.2⟩

end Audit.IR
