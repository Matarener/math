import MCSPAudit.IDictionary
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

def Reads (U : Domain) (s : Env) (f : Signal) (is : Row) :=
  ∀ x y, U x → U y → (∀ i ∈ is, s x i = s y i) → f x = f y
def Narrow (U : Domain) (D : Nat) (s : Env) (f : Signal) :=
  ∃ is : Row, 0 < is.length ∧ is.length ≤ D ∧ Reads U s f is
def Alias (U : Domain) (s : Env) (f : Signal) :=
  ∃ i, Same U f (fun x => s x i)
def Covers (U : Domain) (D : Nat) (C : List Signal) : Prog → Env → Prop
  | [],_ => True
  | .bin g::p,s => Covers U D C p (advance s (.bin g))
  | .ask q::p,s =>
    let f := signal s (.ask q)
    (Alias U s f ∨ ((∃ a ∈ C, Same U f a) ∧ Narrow U D s f)) ∧
    Covers U D C p (advance s (.ask q))

variable {U : Domain} {l : Row} {v s : Env} {D : Nat} {f : Signal}

theorem default_width (q : Query) (h : q.args.length ≤ D) :
    Narrow U D s (signal s (.ask q)) :=
  ⟨q.args,q.pos,h,fun _ _ _ _ e => same_val _ _ _ e⟩

theorem support_query (a : Models U l v s) (n : Narrow U D s f) (b : Nat) :
    ∃ q : Query, q.dst = b ∧ q.args ⊆ l ∧ q.args.length ≤ D ∧
      ∀ x, U x → signal v (.ask q) x = f x := by
  obtain ⟨is,pos,le,h⟩ := n
  have all (i : Nat) := a i
  unfold Have at all
  let w := fun i => Classical.choose (all i)
  have hw (i) : (w i).src ∈ l := (Classical.choose_spec (all i)).1
  have e (i x) (hx : U x) : (w i).read (v x) = s x i := (Classical.choose_spec (all i)).2 x hx
  let js := is.map (fun i => (w i).src)
  let decode := fun z : List Bool => decide (∃ x, U x ∧ js.map (v x) = z ∧ f x = true)
  refine ⟨⟨b,js,by simpa [js] using pos,decode⟩,rfl,?_,by simpa [js] using le,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact hw i
  · intro x hx
    apply Bool.eq_iff_iff.mpr
    change decide (∃ y, U y ∧ js.map (v y) = js.map (v x) ∧ f y = true) = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨y,hy,eq,fy⟩
      rw [← fy]
      apply h x y hx hy
      intro i hi
      have t := List.map_inj_left.mp eq (w i).src (List.mem_map_of_mem hi)
      rw [← e i x hx,← e i y hy,Wire.read,Wire.read,t]
    · exact fun t => ⟨x,hx,rfl,t⟩

def remap (a b : Wire) := Wire.mk a.src (a.sign ^^ b.sign)

theorem support_gate (a : Models U l v s) (g : Op) (b : Nat) :
    ∃ t : Op, t.dst = b ∧ (Inst.bin t).args ⊆ l ∧
      ∀ x, U x → signal v (.bin t) x = signal s (.bin g) x := by
  obtain ⟨i,hi,u⟩ := a g.left.src
  obtain ⟨j,hj,w⟩ := a g.right.src
  refine ⟨⟨b,remap i g.left,remap j g.right,g.isAnd,g.neg⟩,rfl,
    List.cons_subset.mpr ⟨hi,List.cons_subset.mpr ⟨hj,by simp⟩⟩,?_⟩
  intro x hx
  simp only [signal,val,out,applyGate,remap,← u x hx,← w x hx,Wire.read,Bool.xor_assoc]

end Audit.IR
