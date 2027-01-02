import MCSPAudit.OMain
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

abbrev Domain := Bits → Prop
def signal (s : Env) (g : Inst) : Signal := fun x => val g (s x)
def advance (s : Env) (g : Inst) : Env := fun x => tick g (s x)
def Same (U : Domain) (f g : Signal) : Prop :=
  ∃ b : Bool, ∀ x, U x → f x = (g x ^^ b)
def Have (U : Domain) (pool : Row) (v : Env) (f : Signal) : Prop :=
  ∃ a : Wire, a.src ∈ pool ∧ ∀ x, U x → a.read (v x) = f x
def Ext (U : Domain) (l m : Row) (v w : Env) : Prop :=
  ∀ f, Have U l v f → Have U m w f
def Models (U : Domain) (l : Row) (v s : Env) : Prop :=
  ∀ i, Have U l v (fun x => s x i)
def Pays (U : Domain) (l : Row) (v : Env) (C : List Signal) (f : Signal) :=
  Have U l v f ∨ ∃ a ∈ C, Same U f a
noncomputable def debt (U : Domain) (l : Row) (v : Env) (C : List Signal) :=
  C.countP (fun a => decide (¬ Have U l v a))

variable {U : Domain} {l m : Row} {v s w : Env} {C : List Signal} {f g : Signal}

theorem Have.flip (a : Have U l v g) (e : Same U f g) : Have U l v f := by
  obtain ⟨i,h,p⟩ := a
  obtain ⟨b,q⟩ := e
  refine ⟨⟨i.src,i.sign ^^ b⟩,h,?_⟩
  intro x hx
  rw [q x hx,← p x hx]
  simp [Wire.read]

theorem Same.rev (a : Same U f g) : Same U g f := by
  obtain ⟨b,e⟩ := a
  exact ⟨b,fun x hx => by rw [e x hx]; simp⟩

theorem extend (t : Inst) (fresh : t.dst ∉ l) :
    Ext U l (t.dst::l) v (advance v t) ∧
    Have U (t.dst::l) (advance v t) (signal v t) := by
  constructor
  · rintro f ⟨a,h,e⟩
    refine ⟨a,List.mem_cons_of_mem _ h,?_⟩
    intro x hx
    have ne : a.src ≠ t.dst := fun r => fresh (r ▸ h)
    rw [← e x hx]; simp [Wire.read,advance,tick,write,ne]
  · exact ⟨⟨t.dst,false⟩,List.mem_cons_self,fun _ _ => by
      simp [advance,tick,write,Wire.read,signal]⟩

theorem replace (a : Models U l v s) (e : Ext U l m v w)
    {g : Inst} (h : Have U m w (signal s g)) : Models U m w (advance s g) := by
  intro i
  by_cases u : i = g.dst
  · subst i; simpa [advance,tick,write,signal] using h
  · simpa [advance,tick,write,u] using e _ (a i)

theorem debt_le (e : Ext U l m v w) (C : List Signal) :
    debt U m w C ≤ debt U l v C := by
  unfold debt
  apply Guards.count_le
  intro a _ h
  simp only [decide_eq_true_eq] at *
  exact fun c => h (e _ c)

theorem decrease (e : Ext U l m v w) (a : Pays U l v C f)
    (n : ¬ Have U l v f) (h : Have U m w f) :
    debt U m w C < debt U l v C := by
  obtain ⟨b,hb,k⟩ := a.resolve_left n
  have old : ¬ Have U l v b := fun t => n (t.flip k)
  have now : Have U m w b := h.flip k.rev
  clear a
  induction C with
  | nil => simp at hb
  | cons c C ih =>
    have le := debt_le e C
    rcases List.mem_cons.mp hb with rfl|hb
    · unfold debt at *
      simp [old,now] at le ⊢
      omega
    · have lt := ih hb
      have mon := debt_le e [c]
      unfold debt at *
      simp only [List.countP_cons,List.countP_nil] at mon lt ⊢
      omega

end Audit.IR
