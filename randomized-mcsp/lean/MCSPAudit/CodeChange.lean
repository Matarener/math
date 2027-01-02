import MCSPAudit.CodeOuter
namespace Audit.C8.Inner
abbrev Op := Fin 45 × Fin 45

def step (p : Op) (x : Block) : Block :=
  fun i => if i = p.2 ∧ p.1 ≠ p.2 then x i ^^ x p.1 else x i

theorem undo (p : Op) (x : Block) : step p (step p x) = x := by
  funext i
  by_cases a : i = p.2 ∧ p.1 ≠ p.2
  · simp [step,a]
  · simp [step,a]

def run : List Op → Block → Block
  | [], x => x
  | p::l, x => run l (step p x)

theorem run_zero (l : List Op) : run l nilV = nilV := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have e : step p nilV = nilV := by funext i; simp [step,nilV]
    rw [run,e,ih]

theorem run_lin (l : List Op) (x y : Block) : run l (add x y) = add (run l x) (run l y) := by
  induction l generalizing x y with
  | nil => rfl
  | cons p l ih =>
    have e : step p (add x y) = add (step p x) (step p y) := by
      funext i
      simp only [step,add]
      split
      · exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
          ((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _
      · rfl
    rw [run,run,run,e,ih]

theorem run_inj (l : List Op) (x y : Block) (eq : run l x = run l y) : x = y := by
  induction l generalizing x y with
  | nil => exact eq
  | cons p l ih =>
    simpa only [undo] using congrArg (step p) (ih (step p x) (step p y) eq)

def split5 (x : Block) (t : Fin 5) (j : Fin 9) := x ⟨9*t.val+j.val,by omega⟩
def mix (l : List Op) : Twists := fun t x y => split5 (run l (prodV (phi x) (phi y))) t

def decoder (l : List Op) : Change (mix l) where
  read := fun x => split5 (run l x)
  zero := by intro t; rw [run_zero]; rfl
  lin := by intro x y t; rw [run_lin]; rfl
  faithful := by
    intro x h
    apply run_inj l
    rw [run_zero]
    funext k
    have e : (⟨9*(k.val/9) + k.val%9,by omega⟩ : Fin 45) = k := Fin.ext (by simp; omega)
    have z := congrFun (h ⟨k.val/9,by omega⟩) ⟨k.val%9,by omega⟩
    simp only [split5,nilV] at z
    rwa [e] at z
  mul := by intros; rfl
end Audit.C8.Inner
