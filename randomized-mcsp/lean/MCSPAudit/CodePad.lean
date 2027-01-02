import MCSPAudit.CodeCost
namespace Audit.C8
open Classical Packing X7
variable {α β γ : Type}

structure Embed (α β : Type) where
  f : α → β
  inj : ∀ x y, f x = f y → x = y

theorem fits_grid {m : Nat} (A : Grid α) (enough : m ≤ A.pts.length) :
    Nonempty (Embed (Fin m) α) := by
  have aux (t : List α) (n : t.Nodup) (le : m ≤ t.length) :
      ∃ e : Embed (Fin m) α, ∀ i, e.f i ∈ t := by
    clear enough
    induction m generalizing t with
    | zero =>
      exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
    | succ m ih =>
      cases t with
      | nil => simp at le
      | cons a t =>
        obtain ⟨ne,n⟩ := List.nodup_cons.mp n
        obtain ⟨e,h⟩ := ih t n (by simpa using le)
        let f : Fin (m+1) → α := Fin.cases a e.f
        refine ⟨⟨f,?_⟩,?_⟩
        · intro i j
          cases i using Fin.cases <;> cases j using Fin.cases
          · exact fun _ => rfl
          · rename_i j
            exact fun q => False.elim (ne (show a ∈ t from (show a = e.f j from q).symm ▸ h j))
          · rename_i i
            exact fun q => False.elim (ne (show a ∈ t from (show e.f i = a from q) ▸ h i))
          · exact fun q => congrArg Fin.succ (e.inj _ _ q)
        · intro i
          cases i using Fin.cases with
          | zero => exact List.mem_cons_self
          | succ i => exact List.mem_cons_of_mem _ (h i)
  obtain ⟨e,_⟩ := aux A.pts A.nd enough
  exact ⟨e⟩

noncomputable def extend (e : Embed γ α) (x : Vec γ) : Vec α :=
  fun i => if h : ∃ j, e.f j = i then x (choose h) else false

theorem read_back (e : Embed γ α) (x : Vec γ) (i : γ) : extend e x (e.f i) = x i := by
  have h : ∃ j, e.f j = e.f i := ⟨i,rfl⟩
  rw [extend,dif_pos h,e.inj _ _ (choose_spec h)]

noncomputable def pad (e : Embed γ α) (E : Code α β) : Code γ β where
  enc x := E.enc (extend e x)
  zero := by
    have a : extend e nilV = nilV := by funext i; unfold extend; split <;> rfl
    rw [a,E.zero]
  lin x y := by
    have a : extend e (add x y) = add (extend e x) (extend e y) := by
      funext i; simp only [extend,add]; split <;> rfl
    rw [a,E.lin]
  tap i := E.tap (e.f i)
  systematic x i := by rw [E.systematic,read_back]

theorem pad_cost {E : Code α β} {n} (e : Embed γ α) (t : Cost E n) : Cost (pad e E) n := by
  intro P h x hx
  let u : α → Signal := fun i w => extend e (fun j => x j w) i
  have ok : Holds P u := by
    intro i
    by_cases a : ∃ j, e.f j = i
    · have eq : u i = x (choose a) := by funext w; simp [u,extend,a]
      rw [eq]; exact hx _
    · have eq : u i = blank := by funext w; simp [u,extend,a,blank]
      rw [eq]; exact h
  exact t P h u ok

theorem pad_dist {E : Code α β} {l D} (e : Embed γ α) (t : Apart l (image E) D) :
    Apart l (image (pad e E)) D := by
  apply apart_sub t
  rintro _ ⟨x,rfl⟩
  exact ⟨extend e x,rfl⟩

theorem cost_up {E : Code α β} {n m} (c : Cost E n) (le : n ≤ m) : Cost E m := by
  intro P h x hx
  obtain ⟨Q,t,k⟩ := c P h x hx
  exact ⟨Q,t.pad le,k⟩
end Audit.C8
