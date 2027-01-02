import MCSPAudit.PairModel
/-! A deterministic replacement for the random-order independent set step.
The degree of a move counts every rule it touches, even with no neighbor.
Every rule is touched by at most two moves. -/
namespace Audit.Packing
open Classical

def fee (rs : Rules) (d : Bits) := rs.countP (fun r => r.touch d)
def conflict (rs : Rules) (d e : Bits) :=
  rs.any (fun r => r.touch d && r.touch e)
def compatible (rs : Rules) (ms : List Bits) :=
  ∀ r ∈ rs, ms.countP (fun d => r.touch d) ≤ 1

theorem exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Bool) :
    (xs.map (fun x => ys.countP (f x))).sum =
      (ys.map (fun y => xs.countP (fun x => f x y))).sum := by
  induction xs with
  | nil => induction ys with
    | nil => rfl
    | cons y ys ih => simpa only [List.map_cons,List.sum_cons,List.countP_nil,Nat.zero_add] using ih
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys it =>
      simp only [List.map_cons,List.sum_cons,List.countP_cons] at it ⊢
      omega

theorem touch_cap (ms : List Bits) (h : disj ms) (r : Rule) :
    ms.countP (fun d => r.touch d) ≤ 2 := by
  cases r with
  | eq a b | bin _ a b _ =>
    exact Nat.le_trans (count_or ms (fun d => d a) (fun d => d b))
      (Nat.add_le_add (h a) (h b))

theorem budget (rs : Rules) (ms : List Bits) (h : disj ms) :
    (ms.map (fee rs)).sum ≤ 2*rs.length := by
  unfold fee
  rw [exchange ms rs (fun d r => r.touch d)]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have := touch_cap ms h r
    rw [List.map_cons,List.sum_cons,List.length_cons]; omega

theorem neighbors (rs : Rules) (d : Bits) (ms : List Bits) (h : disj (d::ms)) :
    (ms.filter (conflict rs d)).length ≤ fee rs d := by
  rw [← List.countP_eq_length_filter]
  induction rs with
  | nil =>
    apply Nat.le_of_eq
    exact List.countP_eq_zero.mpr (by simp [conflict])
  | cons r rs ih =>
    have cap := touch_cap _ h r
    rw [List.countP_cons] at cap
    have e : conflict (r::rs) d = fun b => (r.touch d && r.touch b) || conflict rs d b := by
      funext b; simp [conflict]
    rw [e,fee,List.countP_cons]
    unfold fee at ih
    cases a : r.touch d with
    | false => simpa using ih
    | true =>
      simp only [a,if_true,Bool.true_and] at cap ⊢
      exact Nat.le_trans (count_or ..) (by omega)

theorem min_head (ms : List Bits) (f : Bits → Nat) (pos : ms ≠ []) :
    ∃ a ts, ms.Perm (a::ts) ∧ ∀ d ∈ ts, f a ≤ f d := by
  have n : ∃ k, ∃ a ∈ ms, f a = k := by
    obtain ⟨a,h⟩ := List.exists_mem_of_ne_nil _ pos
    exact ⟨_,a,h,rfl⟩
  obtain ⟨k,⟨a,ha,rfl⟩,m⟩ := Guards.minimum n
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp ha
  refine ⟨a,u++v,List.perm_middle,fun d hd => m _ ⟨d,?_,rfl⟩⟩
  exact List.perm_middle.mem_iff.mpr (List.mem_cons_of_mem _ hd)

theorem perm_sum {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → Nat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ ih ij => exact ih.trans ij

theorem cheap (rs : Rules) (d : Bits) (xs : List Bits)
    (h : ∀ e ∈ xs, fee rs d ≤ fee rs e) :
    xs.length * fee rs d ≤ (xs.map (fee rs)).sum := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    have := ih (fun _ a => h _ (List.mem_cons_of_mem _ a))
    have := h e List.mem_cons_self
    omega

theorem square (a b : Nat) : 2*a*b ≤ a*a + b*b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    grind

/-- Linear test of the quadratic bound, at all nonnegative integer scales. -/
def Ratio (k j e : Nat) : Prop :=
  ∀ t u : Nat, 2*t*u*k ≤ (2*t*u+t*t)*j + (u*u)*e

theorem enlarge {k j e n m s : Nat} (ih : Ratio k j e) (small : n*n ≤ s)
    (len : m = n+1+k) : Ratio m (j+1) (s+e) := by
  intro t u
  have a := ih t u
  have b := square t (u*n)
  have c := Nat.mul_le_mul_left (u*u) small
  subst m
  grind

theorem greedy (rs : Rules) (ms : List Bits) (h : disj ms) :
    ∃ ys : List Bits, ys ⊆ ms ∧ disj ys ∧ compatible rs ys ∧
      Ratio ms.length ys.length (ms.map (fee rs)).sum := by
  suffices aux : ∀ k, ∀ ms : List Bits, ms.length = k → disj ms →
      ∃ ys : List Bits, ys ⊆ ms ∧ disj ys ∧ compatible rs ys ∧
        Ratio ms.length ys.length (ms.map (fee rs)).sum from aux _ ms rfl h
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro ms len sep
    by_cases empty : ms = []
    · subst ms; exact ⟨[],by simp,sep,by simp [compatible],by simp [Ratio]⟩
    obtain ⟨a,ts,p,m⟩ := min_head ms (fee rs) empty
    let gone := ts.filter (conflict rs a)
    let left := ts.filter (fun d => !conflict rs a d)
    have q : (gone ++ left).Perm ts := List.filter_append_perm _ _
    have dl : disj (a::ts) := fun i => by rw [← p.countP_eq]; exact sep i
    have n : gone.length ≤ fee rs a := neighbors _ _ _ dl
    have z : gone.length * fee rs a ≤ (gone.map (fee rs)).sum :=
      cheap _ _ _ (fun d hd => m d (List.mem_filter.mp hd).1)
    have sz := p.length_eq
    have sz' := q.length_eq
    rw [List.length_cons] at sz
    rw [List.length_append] at sz'
    have sc : disj left := fun i => Nat.le_trans
      ((List.filter_sublist.cons a).countP_le) (dl i)
    obtain ⟨ys,sub,dy,cy,r⟩ := ih left.length (by omega) left rfl sc
    have anti (b : Bits) (hb : b ∈ ys) (u : Rule) (hu : u ∈ rs)
        (e : u.touch a = true) : ¬u.touch b = true := by
      intro f
      have no : (!conflict rs a b) = true := (List.mem_filter.mp (sub hb)).2
      have yes : conflict rs a b = true := List.any_eq_true.mpr ⟨u,hu,by simp [e,f]⟩
      simp [yes] at no
    refine ⟨a :: ys,?_,?_,?_,?_⟩
    · intro b hb
      apply p.mem_iff.mpr
      rcases List.mem_cons.mp hb with rfl|hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_filter.mp (sub hb)).1
    · intro i
      rw [List.countP_cons]
      split
      next e =>
        have c := dl i
        rw [List.countP_cons,if_pos e] at c
        have no := List.countP_eq_zero.mp (show ts.countP (fun d => d i) = 0 by omega)
        rw [List.countP_eq_zero.mpr (fun b hb => no b (List.mem_filter.mp (sub hb)).1)]; decide
      next => exact dy i
    · intro u hu
      rw [List.countP_cons]
      split
      next e =>
        rw [List.countP_eq_zero.mpr (fun b hb => anti b hb u hu e)]; decide
      next => exact cy u hu
    · rw [perm_sum p,List.map_cons,List.sum_cons,← perm_sum q,List.map_append,
        List.sum_append_nat,List.length_cons,← Nat.add_assoc]
      exact enlarge r (n := gone.length)
        (Nat.le_trans (Nat.mul_le_mul_left _ n) (Nat.le_trans z (Nat.le_add_left ..))) (by omega)
end Audit.Packing
