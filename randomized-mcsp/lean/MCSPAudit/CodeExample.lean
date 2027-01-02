import MCSPAudit.CodeChange
namespace Audit.C8.Example

def row (a b c : Bool) (i : Fin 7) : Bool :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => a ^^ b
  | 4 => a ^^ c
  | 5 => b ^^ c
  | _ => a ^^ b ^^ c

set_option maxHeartbeats 2000000 in
theorem row_lin : ∀ a b c d e f : Bool, ∀ i : Fin 7,
    row (a ^^ d) (b ^^ e) (c ^^ f) i = (row a b c i ^^ row d e f i) := by decide

def simplex : Code (Fin 3) (Fin 7) where
  enc x := row (x 0) (x 1) (x 2)
  zero := funext (show ∀ i, row false false false i = false by decide)
  lin x y := funext (row_lin (x 0) (x 1) (x 2) (y 0) (y 1) (y 2))
  tap i := ⟨i.val,by omega⟩
  systematic := by
    intro x i
    have k : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases k with rfl|rfl|rfl <;> rfl

def parity {α : Type} (x : Vec α) : List α → Bool
  | [] => false
  | i::l => x i ^^ parity x l

theorem parity_add {α : Type} (x y : Vec α) (l : List α) :
    parity (add x y) l = (parity x l ^^ parity y l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [parity,parity,parity,ih]
    exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
      ((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _

theorem parity_count {α : Type} (x : Vec α) (l : List α) :
    parity x l = decide (l.countP x % 2 = 1) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [parity,ih,List.countP_cons]
    cases h : x i <;> simp
    by_cases h : l.countP x % 2 = 1
    · simp [h,show (l.countP x + 1) % 2 ≠ 1 by omega]
    · simp [h,show (l.countP x + 1) % 2 = 1 by omega]

set_option maxHeartbeats 2000000 in
theorem even_product : ∀ a b c d e f : Bool,
    parity (prodV (row a b c) (row d e f)) (finGrid 7).pts = false := by decide

theorem even_square {x} (h : Square (image simplex) x) :
    parity x (finGrid 7).pts = false := by
  induction h with
  | zero => rfl
  | mul a b =>
    obtain ⟨x,rfl⟩ := a
    obtain ⟨y,rfl⟩ := b
    exact even_product (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)
  | plus _ _ a b => rw [parity_add,a,b]; rfl

theorem distance : Apart (finGrid 7).pts (image simplex) 2 := by
  rintro x h ⟨i,hi⟩
  have p := even_square h
  rw [parity_count] at p
  have q : 0 < (finGrid 7).pts.countP x := List.countP_pos_iff.mpr ⟨i,(finGrid 7).full i,hi⟩
  simp at p
  omega

theorem example_array {h m : Nat} (ph : 1 ≤ h) (fit : m ≤ 3^h) :
    ∃ (δ : Type) (T : Grid δ) (G : Code (Fin m) δ),
      T.pts.length = 7^h ∧ Apart T.pts (image G) (2^h) ∧ Cost G (h*3*7^h) :=
  array simplex (finGrid 7) distance (by decide) ph fit

theorem instance_fast : Fast 3 1 3 4 (finGrid 7) simplex 2 :=
  ⟨by decide,by decide,by decide,by decide,distance,3,by decide,by decide,by decide,
    dense simplex (finGrid 3) (finGrid 7)⟩
end Audit.C8.Example
