import MCSPAudit.XEnd
namespace Audit.C8
open Classical
abbrev Vec (α : Type) := α → Bool
def nilV {α : Type} : Vec α := fun _ => false
def add {α : Type} (x y : Vec α) : Vec α := fun i => x i ^^ y i
def prodV {α : Type} (x y : Vec α) : Vec α := fun i => x i && y i
def scale {α : Type} (b : Bool) (x : Vec α) : Vec α := fun i => b && x i

structure Space {α : Type} (C : Vec α → Prop) : Prop where
  zero : C nilV
  plus : ∀ {x y}, C x → C y → C (add x y)

inductive Square {α : Type} (C : Vec α → Prop) : Vec α → Prop
  | zero : Square C nilV
  | mul {x y} : C x → C y → Square C (prodV x y)
  | plus {x y} : Square C x → Square C y → Square C (add x y)

structure Grid (α : Type) where
  pts : List α
  full : ∀ i, i ∈ pts
  nd : pts.Nodup

structure Code (α β : Type) where
  enc : Vec α → Vec β
  zero : enc nilV = nilV
  lin : ∀ x y, enc (add x y) = add (enc x) (enc y)
  tap : α → β
  systematic : ∀ x i, enc x (tap i) = x i

variable {α β γ : Type}

def image (E : Code α β) (x : Vec β) := ∃ a, E.enc a = x

def Apart (ys : List β) (C : Vec β → Prop) (D : Nat) :=
  ∀ x, Square C x → (∃ j, x j = true) → D ≤ ys.countP x

theorem image_space (E : Code α β) : Space (image E) := by
  refine ⟨⟨_,E.zero⟩,?_⟩
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  exact ⟨_,E.lin x y⟩

theorem square_mono {C S : Vec β → Prop} (sub : ∀ x, C x → S x)
    {x} (h : Square C x) : Square S x := by
  induction h with
  | zero => exact .zero
  | mul a b => exact .mul (sub _ a) (sub _ b)
  | plus _ _ a b => exact .plus a b

theorem apart_sub {ys : List β} {C S D} (h : Apart ys S D) (sub : ∀ x, C x → S x) :
    Apart ys C D := fun x hx => h x (square_mono sub hx)

theorem map_nd {l : List α} (nd : l.Nodup) (f : α → β) (inj : ∀ x y, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih n⟩
    intro e
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp e
    exact ne (inj _ _ eq ▸ hx)

def finGrid (n : Nat) : Grid (Fin n) where
  pts := List.finRange n
  full := by
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i
      rw [List.finRange_succ]
      cases i using Fin.cases with
      | zero => exact List.mem_cons_self
      | succ j => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (ih j))
  nd := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ,List.nodup_cons]
      exact ⟨by simp; intro x _ h; have := congrArg Fin.val h; simp at this,
        map_nd ih _ (by intro a b h; apply Fin.ext; simpa using congrArg Fin.val h)⟩

theorem cross_nd {xs : List α} {ys : List β} (n : xs.Nodup) (m : ys.Nodup) :
    (xs.flatMap (fun x => ys.map (fun y => (x,y)))).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp n
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨map_nd m _ (by simp),ih nd,?_⟩
    intro p hp q hq e
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨x,hx,k⟩ := List.mem_flatMap.mp hq
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp k
    have t : a = x := congrArg Prod.fst e
    exact ne (t.symm ▸ hx)

def cross (A : Grid α) (B : Grid β) : Grid (α × β) where
  pts := A.pts.flatMap (fun x => B.pts.map (fun y => (x,y)))
  full := fun (x,y) => List.mem_flatMap.mpr ⟨x,A.full _,List.mem_map.mpr ⟨y,B.full _,rfl⟩⟩
  nd := cross_nd A.nd B.nd

theorem cross_size (A : Grid α) (B : Grid β) :
    (cross A B).pts.length = A.pts.length * B.pts.length :=
  X7.flat_size _ _ _ (by simp)

end Audit.C8
