import MCSPAudit.OBasic
namespace Audit.O11
open Program Cut Packing Repair

def star : Row → Rules
  | [] => []
  | i::l => l.map (Rule.eq i)

theorem star_len (l : Row) :
    (star l).length = l.length-1 ∧ (Packing.pins (star l)).length = 2*(l.length-1) := by
  cases l with
  | nil => simp [star,Packing.pins]
  | cons i l =>
    simp only [star,List.length_map,List.length_cons,Nat.add_sub_cancel]
    constructor
    · trivial
    induction l with
    | nil => rfl
    | cons j l ih =>
      unfold Packing.pins at *
      simp only [List.map_cons,List.flatMap_cons,Rule.pins,List.length_append,List.length_cons,
        List.length_nil] at *
      omega

theorem star_one (l : Row) (c : Bool) (d : Bits) (s : solves c (star l) d) :
    ∃ b, ∀ i ∈ l, d i = b := by
  cases l with
  | nil => exact ⟨false,by simp⟩
  | cons a l =>
    refine ⟨d a,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · rfl
    exact Eq.symm (show d a = d i from s (.eq a i) (List.mem_map_of_mem h))

def labels (g : Inst) (x y : Bits) (f : Nat → Nat) (z : Nat) :=
  (changed g.args x y).map f ++ if val g x = val g y then [] else [z]
def rules (g : Inst) (x y : Bits) (f : Nat → Nat) (z : Nat) : Rules :=
  match g with
  | .bin a => block a x y f z
  | .ask _ => star (labels g x y f z)

theorem tie_value (g : Inst) (x y : Bits) (f : Nat → Nat) (z : Nat) (c : Bool)
    (d : Bits) (s : solves c (star (labels g x y f z)) d) :
    val g (mix c d f x y) = pick c (d z) (val g x) (val g y) := by
  obtain ⟨b,h⟩ := star_one _ _ _ s
  have eq : val g (mix c d f x y) = val g (if c ^^ b then y else x) := by
    apply same_val
    intro j hj
    by_cases a : x j = y j
    · simp [mix,pick,a]; split <;> simp [a]
    have t := h (f j) (List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨hj,by simp [a]⟩,rfl⟩)))
    simp only [mix,pick,t]; split <;> rfl
  rw [eq]
  by_cases e : val g x = val g y
  · unfold pick; split <;> split <;> simp [e]
  have a := h z (List.mem_append.mpr (.inr (by simp [e])))
  rw [a,pick]
  split <;> rfl

theorem next_val (g : Inst) (x y : Bits) (f : Nat → Nat) (z : Nat) (c : Bool)
    (d : Bits) (s : solves c (rules g x y f z) d) :
    val g (mix c d f x y) = pick c (d z) (val g x) (val g y) := by
  cases g with
  | bin a => exact next_value a x y f z c d s
  | ask q => exact tie_value _ x y f z c d s

theorem rule_budget (g : Inst) (x y : Bits) (f : Nat → Nat) (z : Nat) :
    (rules g x y f z).length ≤ g.args.length - 1 + (match g with
      | .bin _ => 0 | .ask _ => 1) ∧
    (Packing.pins (rules g x y f z)).length + inc g x y ≤
      dist g.args x y + diff (val g x) (val g y) + toll g := by
  cases g with
  | bin a =>
    constructor
    · simp only [rules,Inst.args]; unfold block spec; split <;> split <;> simp
    · simp only [rules,Inst.args,inc,val,toll,dist_cons,block_cost,costIn]; simp [dist]
  | ask q =>
    let g := Inst.ask q
    have e : (labels g x y f z).length = dist g.args x y + diff (val g x) (val g y) := by
      simp only [labels,List.length_append,List.length_map,changed,dist,List.countP_eq_length_filter]
      by_cases a : val g x = val g y <;> simp [diff,a]
      cases l : val g x <;> cases r : val g y <;> simp_all
    have a : dist g.args x y ≤ q.args.length := List.countP_le_length
    have b : diff (val g x) (val g y) ≤ 1 := by unfold diff; cases val g x ^^ val g y <;> decide
    have p := q.pos
    simp only [rules,inc,toll,star_len]
    change _ ≤ q.args.length-1+1 ∧ _ ≤ dist g.args x y + diff (val g x) (val g y) + (q.args.length-1)
    rw [e]; omega

end Audit.O11
