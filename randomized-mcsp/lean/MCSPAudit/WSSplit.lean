import MCSPAudit.WSLevel
namespace Audit.C8.WS
open RR Inner F512 Classical
variable {β R : Type}

/-- Count polynomial multiples of basis elements whose largest pole
in a completely split fibre is at most a. -/
def capacity (a : Nat) (w : List Nat) := (w.map (fun t => a+1-t)).sum

theorem cap_le (a : Nat) (w : List Nat) :
    w.length * (a+1) ≤ capacity a w + w.sum := by
  induction w with
  | nil => simp [capacity]
  | cons i w ih =>
    unfold capacity at *
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,List.sum_cons]
    omega

/-- Equal labels mean the principal parts at all other branches agree.
For fixed reference z, taking the difference is injective on the fibre. -/
structure Split (A : Pointed β R) (a : Nat) (w : List Nat) where
  label : Fin (512^capacity a w) → Fin (512^((w.length-1)*a))
  diff : Fin (512^capacity a w) → Fin (512^capacity a w) → R
  regular : ∀ z x, label x = label z → InL A a (diff z x)
  faithful : ∀ z x y, label x = label z → label y = label z →
    diff z x = diff z y → x = y

variable {A : Pointed β R} {a : Nat} {w : List Nat}

theorem split_dimension (s : Split A a w) :
    capacity a w ≤ (w.length-1)*a + (a+1-gaps A a) := by
  let M := Fin (512^capacity a w)
  let T := Fin (512^((w.length-1)*a))
  obtain ⟨l,d,m,e⟩ := enumerate A a
  have pick : ∀ i : T, ∃ z : M, ∀ x, s.label x = i → s.label z = i := by
    intro i
    by_cases h : ∃ x, s.label x = i
    · obtain ⟨x,h⟩ := h; exact ⟨x,fun _ _ => h⟩
    · exact ⟨⟨0,Nat.pow_pos (by decide)⟩,fun x e => (h ⟨x,e⟩).elim⟩
  obtain ⟨z,p⟩ := Classical.axiomOfChoice pick
  let f := fun x : M => (s.label x, s.diff (z (s.label x)) x)
  have inj : ∀ x y, f x = f y → x = y := by
    intro x y q
    have r : s.label x = s.label y := congrArg Prod.fst q
    have t : s.diff (z (s.label x)) x = s.diff (z (s.label y)) y := congrArg Prod.snd q
    rw [r] at t
    have u := (p _ y rfl).symm
    exact s.faithful _ _ _ (r.trans u) u t
  let B := finGrid (512^((w.length-1)*a))
  let C := finGrid (512^capacity a w)
  let pairs := B.pts.flatMap (fun i => l.map (fun x => (i,x)))
  have le := fits (map_nd C.nd f inj) (show C.pts.map f ⊆ pairs from by
    intro v h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_flatMap.mpr ⟨_,B.full (s.label x),
      List.mem_map.mpr ⟨_,(m _).mpr (s.regular _ x (p _ x rfl).symm),rfl⟩⟩)
  have size : pairs.length = B.pts.length * l.length := X7.flat_size _ _ _ (by simp)
  rw [List.length_map,size,e,show C.pts.length = 512^capacity a w from List.length_finRange,
    show B.pts.length = 512^((w.length-1)*a) from List.length_finRange,← Nat.pow_add] at le
  exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge le (Nat.pow_lt_pow_right (by decide) h))

theorem split_gaps (s : Split A a w) (p : 0 < w.length) :
    gaps A a + w.length ≤ w.sum + 1 := by
  have u := cap_le a w
  have v := split_dimension s
  have b := gap_le A a
  rw [Nat.mul_succ] at u
  have e : (w.length-1)*a + a = w.length*a := by
    rw [← Nat.succ_mul, show (w.length-1).succ = w.length by omega]
  omega

end Audit.C8.WS
