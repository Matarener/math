import MCSPAudit.RRZeros
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}

variable (A : Pointed β R)

def evalWord (f : R) : Outer β := fun p => A.ev f p.1 p.2
def evaluated (n : Nat) (w : Outer β) := ∃ f, InL A n f ∧ evalWord A f = w

theorem ev_zero : evalWord A (A.con nilV) = nilV := by
  funext p; unfold evalWord; rw [A.ev_con]; rfl

theorem ev_plus (f h : R) : evalWord A (A.plus f h) = add (evalWord A f) (evalWord A h) := by
  funext p; unfold evalWord; rw [A.ev_add]; rfl

theorem ev_times (f h : R) :
    evalWord A (A.times f h) = twist mul (evalWord A f) (evalWord A h) := by
  funext p; unfold evalWord; rw [A.ev_mul]; rfl

theorem ev_space (n : Nat) : Space (evaluated A n) := by
  refine ⟨⟨_,show InL A n (A.con nilV) by unfold InL; rw [A.c0]; omega,ev_zero A⟩,?_⟩
  rintro _ _ ⟨f,hf,rfl⟩ ⟨q,hq,rfl⟩
  exact ⟨_,plus_bound A hf hq,ev_plus A _ _⟩

theorem weight (B : Grid β) {n f} (hf : InL A n f) (z : f ≠ A.con nilV) :
    B.pts.length - n ≤ B.pts.countP (nz (evalWord A f)) := by
  let p := nz (evalWord A f)
  have bd := zeros A z hf (List.Nodup.sublist
    (List.filter_sublist (p := fun i => !(p i))) B.nd) (by
      intro i h
      have u := (List.mem_filter.mp h).2
      simp [p,nz] at u
      exact u)
  have w (l : List β) : (l.filter fun i => !(p i)).length + l.countP p = l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.filter_cons,List.countP_cons,List.length_cons]
      cases e : p i <;> simp <;> omega
  change B.pts.length - n ≤ B.pts.countP p
  have := w B.pts; omega

theorem injective (B : Grid β) {n} (small : n < B.pts.length)
    {f h} (p : InL A n f) (q : InL A n h) (e : evalWord A f = evalWord A h) : f = h := by
  apply byContradiction
  intro ne
  have t := zeros A (fun eq => ne ((A.cancel f h).mp eq)) (plus_bound A p q) B.nd (by
    intro i _
    have u : A.ev f i = A.ev h i := funext fun j => congrFun e (i,j)
    rw [A.ev_add,u,field.char_two])
  omega

theorem ev_many (B : Grid β) {n g} (h : gaps A n ≤ g) (sm : n < B.pts.length) :
    Dim (evaluated A n) (9*(n+1-g)) := by
  obtain ⟨l,d,m,z⟩ := rr_bound A h
  refine ⟨l.map (evalWord A),map_on d _ ?_,?_,by simpa using z⟩
  · exact fun x hx y hy => injective A B sm ((m _).mp hx) ((m _).mp hy)
  · intro x hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,(m _).mp hf,rfl⟩

/-- Only pole orders below the evaluation length matter. -/
def layers (B : Grid β) (g : Nat) (h : gaps A (B.pts.length-1) ≤ g) :
    Layers B g mul where
  L := evaluated A
  space := ev_space A
  mono := by
    rintro a b _ le ⟨f,hf,rfl⟩
    exact ⟨f,Nat.le_trans hf le,rfl⟩
  product := by
    rintro _ _ _ _ ⟨x,p,rfl⟩ ⟨y,q,rfl⟩
    exact ⟨_,product A p q,ev_times A x y⟩
  many := fun _ _ sm => ev_many A B (Nat.le_trans (gap_mono A (by omega)) h) sm
  roots := by
    rintro _ _ _ ⟨f,hf,rfl⟩ nz
    exact weight A B hf (by intro e; apply nz; rw [e,ev_zero])

end Audit.C8.RR
