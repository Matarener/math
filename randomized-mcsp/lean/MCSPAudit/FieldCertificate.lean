import MCSPAudit.FieldCycle
namespace Audit.C8.F512
open Inner

/-- A self-contained field statement for the Std-only project. -/
structure FieldLaws : Prop where
  size : ∃ B : Grid Symbol, B.pts.length = 512
  nontrivial : one ≠ nilV
  sum_comm : ∀ x y : Symbol, add x y = add y x
  sum_assoc : ∀ x y z : Symbol, add (add x y) z = add x (add y z)
  zero : ∀ x : Symbol, add x nilV = x
  char_two : ∀ x : Symbol, add x x = nilV
  prod_comm : ∀ x y, mul x y = mul y x
  prod_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  identity : ∀ x, mul x one = x
  distributive : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  units : ∀ x, x ≠ nilV → ∃ y, mul x y = one

theorem field : FieldLaws := by
  refine ⟨cardinal,?_,?_,?_,?_,?_,comm,assoc,mul_one,add_mul,inverse⟩
  · intro h; exact Bool.noConfusion (congrFun h 0)
  · intro x y; funext i; exact Bool.xor_comm _ _
  · intro x y z; funext i; exact Bool.xor_assoc _ _ _
  · intro x; funext i; simp [add,nilV]
  · intro x; funext i; simp [add,nilV]

/-- A reversible decoder for exactly the field components. -/
def field_decoder : Change (polar mul) := local_map ▸ decoder operations

theorem field_and_map : FieldLaws ∧ mix operations = polar mul := ⟨field,local_map⟩

theorem binary_codes {P g : Nat → Nat} (f : FilteredTower P g mul) :
    Proposition15 P g := concatenate field_decoder (evaluations f)
end Audit.C8.F512
