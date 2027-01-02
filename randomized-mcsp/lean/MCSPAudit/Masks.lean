import MCSPAudit.RepairTests
/-! Section 3. Moves are masks on all signal IDs. A rule is interpreted
relative to the specified corner, so the neutral mask is always zero. -/
namespace Audit.Packing
open Program Classical

inductive Rule where
  | eq (a b : Nat)
  | bin (z a b : Nat) (pol : Bool)
def op (c k u v : Bool) := if c == k then u || v else u && v
def Rule.ok (c : Bool) (d : Bits) : Rule → Prop
  | .eq a b => d a = d b
  | .bin z a b k => d z = op c k (d a) (d b)
def Rule.pins : Rule → List Nat
  | .eq a b => [a,b]
  | .bin z a b _ => [z,a,b]
def Rule.touch (d : Bits) : Rule → Bool
  | .eq a b | .bin _ a b _ => d a || d b

abbrev Rules := List Rule
def pins (rs : Rules) := rs.flatMap Rule.pins
def solves (c : Bool) (rs : Rules) (d : Bits) := ∀ r ∈ rs, r.ok c d
def active (v : List Nat) (d : Bits) := ∃ i ∈ v, d i = true
def disj (xs : List Bits) := ∀ i, xs.countP (fun d => d i) ≤ 1

structure Pack (v : List Nat) (rs : Rules) (c : Bool) (xs : List Bits) : Prop where
  sep : disj xs
  good : ∀ d ∈ xs, solves c rs d
  hit : ∀ d ∈ xs, active v d

theorem Pack.sub {v rs c xs ys} (p : Pack v rs c xs) (h : ys.Sublist xs) :
    Pack v rs c ys :=
  ⟨fun i => Nat.le_trans h.countP_le (p.sep i),
    fun d hd => p.good d (h.subset hd),fun d hd => p.hit d (h.subset hd)⟩

def zero : Bits := fun _ => false
def unitMask (i : Nat) : Bits := fun j => i == j
theorem neutral (c : Bool) (r : Rule) : r.ok c zero := by
  cases r <;> simp [Rule.ok,zero,op]

theorem locality (c : Bool) (d e : Bits) (r : Rule)
    (same : ∀ i ∈ r.pins, d i = e i) (h : r.ok c d) : r.ok c e := by
  cases r with
  | eq a b => rw [Rule.ok,← same a (by simp [Rule.pins]),← same b (by simp [Rule.pins])]; exact h
  | bin z a b k =>
    rw [Rule.ok,← same z (by simp [Rule.pins]),← same a (by simp [Rule.pins]),
      ← same b (by simp [Rule.pins])]
    exact h

theorem absent (c : Bool) (i : Nat) (rs : Rules) (h : i ∉ pins rs) :
    solves c rs (unitMask i) := by
  intro r hr
  apply locality c zero _ r _ (neutral ..)
  intro j hj
  have ne : i ≠ j := fun e => h (List.mem_flatMap.mpr ⟨r,hr,e.symm ▸ hj⟩)
  simp [unitMask,zero,ne]

theorem counting {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ d ∈ xs, f d = true → g d = true) : xs.countP f ≤ xs.countP g :=
  Guards.count_le xs f g h

theorem count_or {α : Type} (xs : List α) (f g : α → Bool) :
    xs.countP (fun d => f d || g d) ≤ xs.countP f + xs.countP g := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons]
    cases f a <;> cases g a <;> simp <;> omega

theorem occ (xs : List Nat) (nd : xs.Nodup) (i : Nat) :
    xs.countP (fun j => j == i) ≤ 1 := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    obtain ⟨ne,nt⟩ := List.nodup_cons.mp nd
    by_cases e : j = i
    · subst j
      rw [List.countP_cons,← List.count_eq_countP,List.count_eq_zero.mpr ne]
      simp
    · simpa [e] using ih nt

theorem count_sum (v ps : List Nat) (nd : v.Nodup) :
    (v.map fun i => ps.count i).sum ≤ ps.length := by
  induction ps with
  | nil => simp; clear nd; induction v <;> simp_all
  | cons j ps ih =>
    have add (t : List Nat) :
        (t.map fun i => (j :: ps).count i).sum =
          (t.map fun i => ps.count i).sum + t.countP (fun i => i == j) := by
      induction t with
      | nil => simp
      | cons a t it =>
        rw [List.map_cons,List.sum_cons,it,List.map_cons,List.sum_cons,List.countP_cons,
          List.count_cons,show (j == a) = (a == j) by apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact eq_comm]
        omega
    rw [add,List.length_cons]
    exact Nat.add_le_add ih (occ v nd _)

/-- Retain at most one member that activates f. No choice of representative
is needed in the rest of the proof. -/
theorem clip (xs : List Bits) (f : Bits → Bool) :
    ∃ ys, List.Sublist ys xs ∧ ys.countP f ≤ 1 ∧
      xs.length ≤ ys.length + (xs.countP f - 1) := by
  induction xs with
  | nil => exact ⟨[],.slnil,by simp,by simp⟩
  | cons a xs ih =>
    obtain ⟨ys,h,b,l⟩ := ih
    by_cases bad : f a = true ∧ 0 < xs.countP f
    · exact ⟨ys,h.cons _,b,by rw [List.length_cons,List.countP_cons,if_pos bad.1]; omega⟩
    · refine ⟨a :: ys,h.cons₂ _,?_,?_⟩
      · have q : ys.countP f ≤ xs.countP f := h.countP_le
        rw [List.countP_cons]; split
        next e => have hz : ¬ 0 < xs.countP f := fun h => bad ⟨e,h⟩; omega
        next => omega
      · rw [List.length_cons,List.length_cons,List.countP_cons]; split <;> omega

/-- A private output can be restored after deleting its rule. -/
structure Extension (i : Nat) (r : Rule) where
  val : Bool → Bits → Bool
  ok : ∀ c d, r.ok c (write d i (val c d))
  cap : ∀ xs ys, disj xs → disj ys →
    (xs.countP (val false) - 1) + (ys.countP (val true) - 1) + 2 ≤ r.pins.length

theorem extend_pack {i : Nat} {r : Rule} {rs : Rules} {v : List Nat}
    (ext : Extension i r) (no : i ∉ pins rs) (c : Bool) {xs : List Bits}
    (h : Pack (v.erase i) rs c xs) (nd : v.Nodup) :
    ∃ ys, Pack v (r::rs) c ys ∧ xs.length ≤ ys.length + (xs.countP (ext.val c) - 1) := by
  obtain ⟨zs,sub,cap,len⟩ := clip xs (ext.val c)
  let change := fun d => write d i (ext.val c d)
  have p := h.sub sub
  refine ⟨zs.map change,⟨?_,?_,?_⟩,by simpa using len⟩
  · intro j
    rw [List.countP_map]
    by_cases e : j = i
    · simpa [change,Function.comp_def,write,e] using cap
    · simpa [change,Function.comp_def,write,e] using p.sep j
  · intro d hd s hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    rcases List.mem_cons.mp hs with rfl|hs
    · exact ext.ok _ _
    · apply locality c a _ s _ (p.good a ha s hs)
      intro j hj
      have ne : j ≠ i := by
        intro eq; subst j; exact no (List.mem_flatMap.mpr ⟨s,hs,hj⟩)
      simp [change,write,ne]
  · intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    obtain ⟨j,hj,e⟩ := p.hit a ha
    have ne : j ≠ i := by intro eq; subst j; exact nd.not_mem_erase hj
    exact ⟨j,List.mem_of_mem_erase hj,by simp [change,write,ne,e]⟩
end Audit.Packing
