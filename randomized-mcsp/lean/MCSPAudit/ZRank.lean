import MCSPAudit.ZPromote
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical

theorem cube_list {u B} (h : u ∈ IR.cube B) :
    ∃ l, l.Sublist B ∧ parityOf l = u := by
  induction B generalizing u with
  | nil =>
    simp [IR.cube] at h; subst u
    exact ⟨[],List.Sublist.refl _,rfl⟩
  | cons a B ih =>
    rcases List.mem_append.mp h with p|p
    · obtain ⟨l,le,e⟩ := ih p
      exact ⟨l,le.cons a,e⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp p
      obtain ⟨l,le,rfl⟩ := ih hv
      exact ⟨a::l,le.cons₂ a,rfl⟩

def InSpan (U : Domain) (B : List Signal) (k : Bits) (s : Env) :=
  ∀ i, k i = true → IR.Span U B (fun x => s x i)

theorem xor_span {U B k s} (a : InSpan U B k s) (g : Op) (e : move false k g = true) :
    IR.Span U B (signal s (.bin g)) := by
  simp [move,both] at e
  obtain ⟨l,hl,b,u⟩ := a _ e.2.1
  obtain ⟨r,hr,c,v⟩ := a _ e.2.2
  obtain ⟨m,hm,q⟩ := cube_list (cube_closed (cube_sub hl) (cube_sub hr))
  refine ⟨m,hm,(b ^^ g.left.sign) ^^ (c ^^ g.right.sign) ^^ g.neg,?_⟩
  intro x hx
  have p : s x g.left.src = (parityOf l x ^^ b) := u x hx
  have d : s x g.right.src = (parityOf r x ^^ c) := v x hx
  simp only [signal,val,out,applyGate,logic,e.1,Bool.false_eq_true,if_false,p,d,q,IR.combine]
  simp only [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem span_next {U B k s g} (a : InSpan U B k s)
    (b : match g with
      | Inst.bin _ => True
      | Inst.ask _ => IR.Span U B (signal s g)) :
    InSpan U B (updateK k g) (advance s g) := by
  intro i hi
  by_cases e : i = g.dst
  · subst i
    cases g with
    | bin g => simp [updateK,Inst.dst,write] at hi
    | ask q =>
      simp only [advance,tick,write,if_true]
      exact b
  · have u : k i = true := by
      cases g <;> simp [Inst.dst] at e <;> simpa [updateK,write,e] using hi
    simpa [advance,tick,write,e] using a _ u

theorem rank_safe {U D B p s k} (d : 2 ≤ D) (h : AllRank U D B p s) (a : InSpan U B k s) :
    AllRank U D B (promote false p k) s := by
  induction p generalizing s k with
  | nil => trivial
  | cons g p ih =>
    cases g with
    | ask q => exact ⟨h.1,ih h.2 (span_next (g := .ask q) a h.1.1)⟩
    | bin g =>
      have u := ih (s := advance s (.bin g)) h (span_next (g := .bin g) a trivial)
      rw [promote]
      split
      next e => exact ⟨⟨xor_span a g e,d⟩,u⟩
      · exact u

end Audit.Comp
