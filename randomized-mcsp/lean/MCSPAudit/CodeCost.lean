import MCSPAudit.CodeTensor
namespace Audit.C8
open Packing X7
abbrev Pool := Signal → Prop
abbrev Holds (P : Pool) {α : Type} (x : α → Signal) := ∀ i, P (x i)
def batchOut {α β : Type} (E : Code α β) (x : α → Signal) (j : β) : Signal :=
  fun w => E.enc (fun i => x i w) j

/-- A prefix that can precede every continuation using the enlarged pool. -/
structure Run (P Q : Pool) (n : Nat) : Prop where
  keep : ∀ f, P f → Q f
  prepend : ∀ {k fs}, Can (fun _ => True) Q k fs → Can (fun _ => True) P (k+n) fs

variable {α β γ δ : Type} {P Q W : Pool} {n m : Nat}
theorem idle (P : Pool) : Run P P 0 := ⟨fun _ h => h,fun h => h⟩
theorem Run.thenRun (p : Run P Q n) (q : Run Q W m) : Run P W (n+m) := by
  refine ⟨fun f h => q.keep f (p.keep f h),?_⟩
  intro k fs h
  rw [Nat.add_comm n m,← Nat.add_assoc]
  exact p.prepend (q.prepend h)
theorem Run.pad (p : Run P Q n) (le : n ≤ m) : Run P Q m := by
  have a (d : Nat) : Run P Q (n+d) := by
    induction d with
    | zero => exact p
    | succ d ih => exact ⟨p.keep,fun h => .skip (ih.prepend h)⟩
  simpa [Nat.add_sub_of_le le] using a (m-n)

def Cost (E : Code α β) (n : Nat) := ∀ P : Pool, P blank →
  ∀ x : α → Signal, Holds P x → ∃ Q, Run P Q n ∧ Holds Q (batchOut E x)

theorem parallel (A : Grid α) (task : α → β → Signal)
    (single : ∀ Q, (∀ f, P f → Q f) → ∀ i, ∃ W, Run Q W n ∧ Holds W (task i)) :
    ∃ W, Run P W (A.pts.length*n) ∧ ∀ i, Holds W (task i) := by
  have aux (l : List α) :
      ∃ W, Run P W (l.length*n) ∧ ∀ i ∈ l, Holds W (task i) := by
    induction l with
    | nil => exact ⟨P,by simpa using idle P,by simp⟩
    | cons i l ih =>
      obtain ⟨Q,r,ok⟩ := ih
      obtain ⟨W,t,h⟩ := single Q r.keep i
      rw [List.length_cons,Nat.succ_mul]
      refine ⟨W,r.thenRun t,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|k
      · exact h
      · exact fun u => t.keep _ (ok j k u)
  obtain ⟨W,t,h⟩ := aux A.pts
  exact ⟨W,t,fun i => h i (A.full i)⟩

theorem linear_cost (h : P blank) (x : α → Signal) (hx : Holds P x)
    (a : Vec α) (l : List α) :
    ∃ Q, Run P Q l.length ∧ Q (fun w => dot l a (fun i => x i w)) := by
  induction l with
  | nil => exact ⟨P,idle _,h⟩
  | cons i l ih =>
    obtain ⟨Q,t,q⟩ := ih
    let b : Signal := fun w => a i && x i w
    let c : Signal := fun w => dot l a (fun i => x i w)
    have hb : Q b := by
      unfold b
      cases a i
      · exact t.keep _ h
      · simpa using t.keep _ (hx i)
    let W := fun f => Q f ∨ f = plus b c
    have u : Run Q W 1 := ⟨fun _ z => .inl z,fun y => .gate hb q trivial y⟩
    exact ⟨W,t.thenRun u,.inr rfl⟩

theorem dense (E : Code α β) (A : Grid α) (B : Grid β) : Cost E (B.pts.length*A.pts.length) := by
  intro P h x hx
  let task := fun j (_ : Unit) => batchOut E x j
  obtain ⟨W,t,g⟩ := parallel (P := P) (n := A.pts.length) B task (by
    intro Q r j
    obtain ⟨W,t,l⟩ := linear_cost (r _ h) x (fun i => r _ (hx i))
      (fun i => E.enc (unitV i) j) A.pts
    have e : batchOut E x j = _ := funext (fun w => factor E A (fun i => x i w) j)
    exact ⟨W,t,fun _ => by unfold task; rw [e]; exact l⟩)
  exact ⟨W,t,fun j => g j ()⟩

theorem tensor_cost (B : Grid β) (C : Grid γ)
    {E : Code α β} {F : Code γ δ} (e : Cost E n) (f : Cost F m) :
    Cost (tensor E F) (C.pts.length*n + B.pts.length*m) := by
  intro P h x hx
  let first := fun j => batchOut E (fun i => x (i,j))
  obtain ⟨Q,t,g⟩ := parallel (P := P) (n := n) C first
    (fun _ r j => e _ (r _ h) _ (fun i => r _ (hx (i,j))))
  let second := fun i => batchOut F (fun j => first j i)
  obtain ⟨W,s,k⟩ := parallel (P := Q) (n := m) B second
    (fun _ r i => f _ (r _ (t.keep _ h)) _ (fun j => r _ (g j i)))
  exact ⟨W,t.thenRun s,fun z => k z.1 z.2⟩

theorem as_circuit {E : Code α β} (e : Cost E n) (B : Grid β) (ids : Row)
    (x : α → Signal) (h : Holds (Base ids) x) :
    Circuit ids n (B.pts.map (batchOut E x)) := by
  obtain ⟨Q,t,k⟩ := e _ (.inl rfl) x h
  rw [← Nat.zero_add n]
  apply t.prepend
  apply Can.done
  intro f hf
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
  exact k j
end Audit.C8
