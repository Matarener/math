import MCSPAudit.RRCount
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}

variable (A : Pointed β R)

theorem sep {i j} (ne : i ≠ j) :
    ∃ f, A.ev f i = F512.one ∧ A.ev f j = nilV := by
  obtain ⟨h,p⟩ := A.distinct i j ne
  let u := A.plus h (A.con (A.ev h j))
  have z : A.ev u j = nilV := by unfold u; rw [A.ev_add,A.ev_con,field.char_two]
  have t : A.ev u i ≠ nilV := by
    unfold u
    rw [A.ev_add,A.ev_con]
    intro e
    apply p
    funext k
    have r : (A.ev h i k ^^ A.ev h j k) = false := congrFun e k
    cases a : A.ev h i k <;> cases b : A.ev h j k <;> simp_all
  obtain ⟨c,hc⟩ := inverse _ t
  refine ⟨A.times (A.con c) u,?_,?_⟩
  · rw [A.ev_mul,A.ev_con,comm,hc]
  · rw [A.ev_mul,z,comm,zero_mul]

theorem indicator (i : β) (l : List β) :
    ∃ f, A.ev f i = F512.one ∧ ∀ j ∈ l, i ≠ j → A.ev f j = nilV := by
  induction l with
  | nil => exact ⟨A.con F512.one,A.ev_con _ _,by simp⟩
  | cons j l ih =>
    obtain ⟨x,u,v⟩ := ih
    by_cases e : i = j
    · refine ⟨x,u,?_⟩
      intro k hk ne; exact v k ((List.mem_cons.mp hk).resolve_left (by grind)) ne
    obtain ⟨y,p,q⟩ := sep A e
    refine ⟨A.times x y,by rw [A.ev_mul,u,p,mul_one],?_⟩
    intro k hk ne
    rw [A.ev_mul]
    rcases List.mem_cons.mp hk with rfl|h
    · rw [q,comm,zero_mul]
    · rw [v _ h ne,zero_mul]

def Separates (l : List β) (n : Nat) :=
  ∀ i ∈ l, ∃ f, InL A n f ∧ A.ev f i = F512.one ∧ ∀ j ∈ l, i ≠ j → A.ev f j = nilV

theorem finite_sep (l : List β) : ∃ n, Separates A l n := by
  suffices ∀ s : List β, ∃ n, ∀ i ∈ s, ∃ f, InL A n f ∧ A.ev f i = F512.one ∧
      ∀ j ∈ l, i ≠ j → A.ev f j = nilV from this l
  intro s
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons i s ih =>
    obtain ⟨n,u⟩ := ih
    obtain ⟨f,p,q⟩ := indicator A i l
    refine ⟨max n (A.pole f),?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact ⟨f,Nat.le_max_right _ _,p,q⟩
    · obtain ⟨y,v,w⟩ := u _ h
      exact ⟨y,Nat.le_trans v (Nat.le_max_left _ _),w⟩

end Audit.C8.RR
