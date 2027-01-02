import MCSPAudit.PackingTests
namespace Audit.Spec
open Packing Program
variable {α β : Type}

def sm (l : List α) (f : α → Int) := (l.map f).sum
def mass (l : List α) : Int := l.length
@[simp] theorem snil (f : α → Int) : sm [] f = 0 := rfl
theorem sc (x : α) (l : List α) (f : α → Int) :
    sm (x::l) f = f x + sm l f := by simp [sm]
theorem seq (l : List α) {f g : α → Int} (h : ∀ x ∈ l, f x = g x) : sm l f = sm l g :=
  congrArg List.sum (List.map_congr_left h)
theorem sle (l : List α) {f g : α → Int} (h : ∀ x ∈ l, f x ≤ g x) : sm l f ≤ sm l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    rw [sc,sc]
    exact Int.add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
theorem konst (l : List α) (a : Int) : sm l (fun _ => a) = mass l*a := by
  induction l with
  | nil => simp [mass]
  | cons x l ih => rw [sc,ih]; simp only [mass,List.length_cons,Int.natCast_add]; grind
theorem nn (l : List α) {f : α → Int} (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sm l f := by
  have a := sle l (f := fun _ => 0) h
  simpa [konst] using a
theorem sa (l : List α) (f g : α → Int) :
    sm l (fun x => f x + g x) = sm l f + sm l g := by
  induction l <;> simp only [sc,snil] <;> grind
theorem ss (l : List α) (f g : α → Int) :
    sm l (fun x => f x - g x) = sm l f - sm l g := by
  induction l <;> simp only [sc,snil] <;> grind
theorem sl (l : List α) (a : Int) (f : α → Int) :
    sm l (fun x => a * f x) = a * sm l f := by
  induction l <;> simp only [sc,snil] <;> grind
theorem sr (l : List α) (a : Int) (f : α → Int) :
    sm l (fun x => f x * a) = sm l f * a := by
  induction l <;> simp only [sc,snil] <;> grind
theorem swap (l : List α) (t : List β) (f : α → β → Int) :
    sm l (fun i => sm t (f i)) = sm t (fun j => sm l (fun i => f i j)) := by
  induction l with
  | nil => simp [konst]
  | cons x l ih => simp only [sc,sa,ih]
theorem sapp (l r : List α) (f : α → Int) : sm (l++r) f = sm l f + sm r f := by
  induction l <;> simp only [List.nil_append,List.cons_append,sc,snil] <;> grind
theorem smap (l : List α) (g : α → β) (f : β → Int) :
    sm (l.map g) f = sm l (fun x => f (g x)) := by simp [sm,Function.comp_def]
theorem sq (x : Int) : 0 ≤ x^2 := by
  have aux (z : Int) (h : 0 ≤ z) := Int.mul_nonneg h h
  by_cases h : 0 ≤ x
  · have := aux x h; grind
  · have := aux (-x) (by omega); grind
theorem mass_pos {l : List α} (h : 0 < l.length) : 0 < mass l := by unfold mass; omega
theorem total_cast (l : List Bits) (f : Bits → Nat) :
    (total l f : Int) = sm l (fun x => (f x : Int)) := by
  induction l <;> simp_all [total,sm]

def sign (b : Bool) : Int := if b then -1 else 1
def z (i : Nat) (x : Bits) := sign (x i)
def dot (Ω : List Bits) (f g : Signal) := sm Ω (fun x => sign (f x)*sign (g x))
def coef (Ω : List Bits) (f : Signal) (i : Nat) := dot Ω f (fun x => x i)
def energy (ids : List Nat) (a : Nat → Int) := sm ids (fun i => (a i)^2)
def lin (ids : List Nat) (a : Nat → Int) (x : Bits) := sm ids (fun i => a i*z i x)
theorem s2 (b : Bool) : (sign b)^2 = 1 := by cases b <;> decide
theorem sprod (b : Bool) : sign b * sign b = 1 := by cases b <;> decide
theorem sdiff (a b : Bool) : sign a * sign b = 1 - 2*(diff a b : Int) := by
  cases a <;> cases b <;> decide
end Audit.Spec
