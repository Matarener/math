import MCSPAudit.Systematic
namespace Audit.C8
open Classical
variable {α β γ δ : Type}

noncomputable def unitV (i : α) : Vec α := fun j => decide (i = j)
def dot : List α → Vec α → Vec α → Bool
  | [],_,_ => false
  | i::t,a,x => (a i && x i) ^^ dot t a x

theorem factor (E : Code α β) (A : Grid α) (x : Vec α) (b : β) :
    E.enc x b = dot A.pts (fun i => E.enc (unitV i) b) x := by
  let part (l : List α) : Vec α := fun i => if i ∈ l then x i else false
  have aux (l : List α) (nd : l.Nodup) :
      E.enc (part l) b = dot l (fun i => E.enc (unitV i) b) x := by
    induction l with
    | nil =>
      rw [show part [] = nilV by funext i; simp [part,nilV],E.zero]; rfl
    | cons i l ih =>
      obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
      have e : part (i::l) = add (scale (x i) (unitV i)) (part l) := by
        funext j
        by_cases q : j = i
        · simp [part,add,scale,unitV,q,ne]
        · simp [part,add,scale,unitV,q,Ne.symm q]
      rw [e,E.lin,dot]
      change (E.enc (scale (x i) (unitV i)) b ^^ E.enc (part l) b) = _
      rw [ih n]
      cases x i
      · rw [show scale false (unitV i) = nilV by funext j; simp [scale,nilV],E.zero]
        simp [nilV]
      · rw [show scale true (unitV i) = unitV i by funext j; simp [scale]]
        simp
  simpa only [show part A.pts = x by funext i; simp [part,A.full]] using aux A.pts A.nd

theorem pass_dot (E : Code γ δ) (d : δ) (l : List α) (a : Vec α) (x : α → Vec γ) :
    E.enc (fun j => dot l a (fun i => x i j)) d = dot l a (fun i => E.enc (x i) d) := by
  induction l with
  | nil => change E.enc nilV d = _; rw [E.zero]; rfl
  | cons i l ih =>
    change E.enc (add (scale (a i) (x i)) (fun j => dot l a (fun k => x k j))) d = _
    rw [E.lin]
    unfold add
    rw [ih,dot]
    cases a i
    · rw [show scale false (x i) = nilV by funext j; simp [scale,nilV],E.zero]
      simp [nilV]
    · rw [show scale true (x i) = x i by funext j; simp [scale]]
      simp

def tensor (E : Code α β) (F : Code γ δ) : Code (α × γ) (β × δ) where
  enc x p := F.enc (fun j => E.enc (fun i => x (i,j)) p.1) p.2
  zero := by
    funext p
    change F.enc (fun _ => E.enc nilV p.1) p.2 = _
    rw [E.zero]
    change F.enc nilV p.2 = _
    rw [F.zero]; rfl
  lin x y := by
    funext p
    let u := fun (f : Vec (α × γ)) (j : γ) => E.enc (fun i => f (i,j)) p.1
    have e : u (add x y) = add (u x) (u y) := by
      funext j; exact congrFun (E.lin (fun i => x (i,j)) (fun i => y (i,j))) p.1
    exact congrFun ((congrArg F.enc e).trans (F.lin _ _)) p.2
  tap p := (E.tap p.1,F.tap p.2)
  systematic x p := by rw [F.systematic,E.systematic]

theorem commute (A : Grid α) (E : Code α β) (F : Code γ δ) (x : Vec (α × γ))
    (b : β) (d : δ) :
    (tensor E F).enc x (b,d) = E.enc (fun i => F.enc (fun j => x (i,j)) d) b := by
  change F.enc (fun j => E.enc (fun i => x (i,j)) b) d = _
  have e (j : γ) := factor E A (fun i => x (i,j)) b
  rw [funext e, factor E A (fun i => F.enc (fun j => x (i,j)) d)]
  exact pass_dot F d _ _ (fun i j => x (i,j))

theorem restrict_square {C : Vec β → Prop} {S : Vec δ → Prop} (φ : δ → β)
    (h : ∀ x, C x → S (fun i => x (φ i))) {x} (e : Square C x) :
    Square S (fun i => x (φ i)) := by
  induction e with
  | zero => exact .zero
  | mul u v => exact .mul (h _ u) (h _ v)
  | plus _ _ u v => exact .plus u v

theorem tensor_distance (A : Grid α) (B : Grid β) (T : Grid δ)
    {E : Code α β} {F : Code γ δ} {d e : Nat}
    (h : Apart B.pts (image E) d) (k : Apart T.pts (image F) e) :
    Apart (cross B T).pts (image (tensor E F)) (d*e) := by
  intro x sx nz
  obtain ⟨⟨b,t⟩,v⟩ := nz
  have col : Square (image E) (fun i => x (i,t)) := by
    apply restrict_square (fun i => (i,t)) _ sx
    rintro _ ⟨u,rfl⟩
    exact ⟨_,funext (fun i => (commute A E F u i t).symm)⟩
  have row (i : β) : Square (image F) (fun j => x (i,j)) := by
    apply restrict_square (fun j => (i,j)) _ sx
    rintro _ ⟨u,rfl⟩
    exact ⟨fun j => E.enc (fun a => u (a,j)) i,rfl⟩
  have low := h _ col ⟨b,v⟩
  have count (l : List β) :
      l.countP (fun i => x (i,t))*e ≤
        (l.flatMap (fun i => T.pts.map (fun j => (i,j)))).countP x := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.countP_append,List.countP_map,List.countP_cons,Nat.add_mul]
      split
      next hi =>
        have u := k _ (row i) ⟨t,hi⟩
        rw [Nat.one_mul,Nat.add_comm]
        exact Nat.add_le_add u ih
      · simp; omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ low) (count _)
end Audit.C8
