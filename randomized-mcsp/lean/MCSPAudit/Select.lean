import MCSPAudit.Guards
/-! Top-down selection, using the reverse order for the accumulator.
No test of independence is made conditional on the chosen input. -/
namespace Audit.Guards
open Classical

def Follows (r : Row) (rs : Rows) :=
  ∀ x y, Agree x y rs → parity x r = parity y r

noncomputable def greedy : Rows → Rows
  | [] => []
  | r :: rs => if Follows r rs then greedy rs else r :: greedy rs

theorem selection (rs : Rows) :
    (greedy rs).Sublist rs ∧ ∀ x y, Agree x y (greedy rs) → Agree x y rs := by
  induction rs with
  | nil => exact ⟨.slnil,fun _ _ h => h⟩
  | cons r rs ih =>
    rw [greedy]
    split
    next h =>
      refine ⟨ih.1.cons _, fun x y e => ?_⟩
      have t := ih.2 x y e
      exact (agree_cons ..).mpr ⟨h x y t,t⟩
    next =>
      refine ⟨ih.1.cons₂ _, fun x y e => ?_⟩
      simp only [agree_cons] at *
      exact ⟨e.1,ih.2 x y e.2⟩

theorem rev_agree (x y : Bits) (rs : Rows) :
    Agree x y rs.reverse ↔ Agree x y rs := by simp [Agree]

noncomputable def topDown : Reducer where
  keep rs := (greedy rs.reverse).reverse
  part rs := by simpa using (selection rs.reverse).1.reverse
  sound rs x y h := (rev_agree ..).mp
    ((selection rs.reverse).2 x y ((rev_agree ..).mp h))

/-- Surjectivity on the relevant coordinates suffices. No need to realize
arbitrary assignments simultaneously on different paths. -/
def Rich (Ω : List Bits) (t : Tests) :=
  ∀ x : Bits, ∃ y ∈ Ω, ∀ s ∈ t, s.eval x = s.eval y

theorem rich_of_coords (Ω : List Bits) (t : Tests)
    (realize : ∀ x : Bits, ∃ y ∈ Ω, ∀ i ∈ t.flatMap Side.row, x i = y i) :
    Rich Ω t := by
  intro x
  obtain ⟨y,hy,h⟩ := realize x
  refine ⟨y,hy,fun s hs => Side.stable ?_⟩
  have all : ∀ r : Row, (∀ i ∈ r, x i = y i) → parity x r = parity y r := by
    intro r
    induction r with
    | nil => simp [parity]
    | cons i r ih =>
      intro q
      simp [parity, q i (by simp), ih (fun j hj => q j (by simp [hj]))]
  exact all s.row (fun i hi => h i (List.mem_flatMap.mpr ⟨s,hs,hi⟩))

theorem rich_mono {Ω : List Bits} {t u : Tests} (h : Rich Ω t) (hs : u ⊆ t) :
    Rich Ω u := by
  intro x
  obtain ⟨y,hy,e⟩ := h x
  exact ⟨y,hy,fun s a => e s (hs a)⟩

noncomputable def kept (t : Tests) := (greedy (t.map Side.row)).length

theorem ready_of_kept {Ω : List Bits} {t : Tests} (h : Rich Ω t)
    (n : Nat) (le : n ≤ kept t) : Ready Ω n t := by
  induction t generalizing n with
  | nil =>
    simp [kept,greedy] at le
    exact ⟨[],by simp,by simp [le], trivial⟩
  | cons s t ih =>
    have rt := rich_mono h (show t ⊆ s :: t by simp)
    by_cases hn : n ≤ kept t
    · obtain ⟨u,sub,len,ind⟩ := ih rt n hn
      exact ⟨u,List.subset_cons_of_subset s sub,len,ind⟩
    simp only [kept,List.map_cons,greedy] at le
    unfold kept at hn
    split at le
    next => contradiction
    next fresh =>
      rw [List.length_cons] at le
      obtain ⟨u,sub,len,ind⟩ := ih rt (n-1) (by unfold kept; omega)
      refine ⟨s :: u,List.cons_subset_cons s sub,by simp; omega,?_,ind⟩
      unfold Follows at fresh
      simp only [not_forall] at fresh
      obtain ⟨x,y,eq,ne⟩ := fresh
      obtain ⟨a,ha,ea⟩ := h x
      obtain ⟨b,hb,eb⟩ := h y
      refine ⟨a,ha,b,hb,?_,?_⟩
      · intro z hz
        have mem := sub hz
        rw [← ea z (by simp [mem]), ← eb z (by simp [mem])]
        exact Side.stable (eq _ (List.mem_map.mpr ⟨z,mem,rfl⟩))
      · rw [← ea s (by simp), ← eb s (by simp)]
        simp [Side.eval, ne]

/-- The visited ANDs in bottom-to-top order, including a possible blocker. -/
def visited (x : Bits) : Path → Tests
  | [] => []
  | .plus _ _ :: p => visited x p
  | .gate s _ :: p => (if s.eval x then visited x p else []) ++ [s]

theorem visited_rows (x : Bits) (p : Path) :
    (visited x p).map Side.row = (Path.locks x p).reverse := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    cases z with
    | plus => exact ih
    | gate s i => cases e : s.eval x <;> simp [visited, Path.locks, e, ih]

/-- Emit the strict AND ancestors when the preceding rank is at least four.
Overcharging dependent rows here is safe. -/
noncomputable def bills : Tests → List Tests
 | [] => []
 | _ :: t => if 4 ≤ kept t then t :: bills t else bills t

theorem enough (t : Tests) : kept t ≤ 4 + (bills t).length := by
  induction t with
  | nil => simp [kept,greedy]
  | cons s t ih =>
    have step : kept (s :: t) ≤ kept t + 1 := by
      simp only [kept,List.map_cons,greedy]
      split <;> (try rw [List.length_cons]) <;> omega
    rw [bills]
    split <;> (try rw [List.length_cons]) <;> omega

theorem extra_le (x : Bits) (p : Path) :
    Path.extra topDown x p ≤ (bills (visited x p)).length := by
  have h := enough (visited x p)
  simp only [kept, visited_rows] at h
  simp only [Path.extra, topDown, List.length_reverse]
  omega

theorem visited_pass (x : Bits) (p : Path) :
    pass (visited x p).tail x = true := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    cases z with
    | plus => exact ih
    | gate s i =>
      cases e : s.eval x with
      | false => simp [visited,e,pass]
      | true =>
        cases h : visited x p <;> simp [visited,e,h,pass] at * <;> assumption

theorem bills_ok (x : Bits) (t u : Tests) (mem : u ∈ bills t)
    (hp : pass t.tail x = true) :
    u ⊆ t ∧ 4 ≤ kept u ∧ pass u x = true := by
  induction t with
  | nil => simp [bills] at mem
  | cons s t ih =>
    have ht : pass t x = true := hp
    have ht' : pass t.tail x = true := by
      cases t <;> simp [pass] at * <;> grind
    have step (m : u ∈ bills t) : u ⊆ s :: t ∧ 4 ≤ kept u ∧ pass u x = true := by
      have e := ih m ht'
      exact ⟨List.subset_cons_of_subset s e.1,e.2⟩
    rw [bills] at mem
    split at mem
    next h =>
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨by simp,h,ht⟩
      · exact step m
    next => exact step mem

theorem charge_ready (Ω : List Bits) (x : Bits) (p : Path) (u : Tests)
    (rich : Rich Ω (visited x p)) (mem : u ∈ bills (visited x p)) :
    Ready Ω 4 u ∧ pass u x = true := by
  obtain ⟨sub,h,ok⟩ := bills_ok x _ _ mem (visited_pass x p)
  exact ⟨ready_of_kept (rich_mono rich sub) 4 h,ok⟩
end Audit.Guards
