import MCSPAudit.IRank
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

def cube : List Signal → List Signal
  | [] => [fun _ => false]
  | a::b => cube b ++ (cube b).map (combine a)

theorem cube_size (B : List Signal) : (cube B).length = 2^B.length := by
  induction B with
  | nil => rfl
  | cons a B ih => simp [cube,ih,Nat.pow_succ,Nat.mul_two]

theorem cube_sub {l B : List Signal} (h : l.Sublist B) : parityOf l ∈ cube B := by
  induction h with
  | slnil => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_append_left _ ih
  | cons₂ _ _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

theorem cube_closed {a b : Signal} {B : List Signal}
    (x : a ∈ cube B) (y : b ∈ cube B) : combine a b ∈ cube B := by
  induction B generalizing a b with
  | nil =>
    simp [cube] at x y
    subst a; subst b
    exact List.mem_cons_self
  | cons f B ih =>
    rw [cube,List.mem_append] at x y ⊢
    rcases x with x|x <;> rcases y with y|y
    · exact .inl (ih x y)
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp y
      have e : combine a (combine f g) = combine f (combine a g) := by
        funext i; simp [combine,Bool.xor_left_comm]
      rw [e]; exact .inr (List.mem_map_of_mem (ih x hg))
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp x
      have e : combine (combine f g) b = combine f (combine g b) := by
        funext i; simp [combine]
      rw [e]; exact .inr (List.mem_map_of_mem (ih hg y))
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp x
      obtain ⟨h,hh,rfl⟩ := List.mem_map.mp y
      have e : combine (combine f g) (combine f h) = combine g h := by
        funext i; unfold combine; cases f i <;> cases g i <;> cases h i <;> rfl
      rw [e]; exact .inl (ih hg hh)

end Audit.IR
