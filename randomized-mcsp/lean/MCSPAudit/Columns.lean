import MCSPAudit.Trees

/-! Section 6. Direct doubling proof for missing and identical columns.
Rows are actual lists of variable occurrences. Repeated variables cancel. -/
namespace Audit
namespace Col

def coeff (i : Nat) (r : Row) : Bool := parity (fun j => i == j) r
def column (rs : Rows) (i : Nat) : Rows := rs.filter (coeff i)
def flip (x : Bits) (i : Nat) : Bits := fun j => x j ^^ (i == j)

theorem flip_parity (x : Bits) (i : Nat) (r : Row) :
    parity (flip x i) r = (parity x r ^^ coeff i r) := by
  induction r with
  | nil => rfl
  | cons j t ih =>
    simp only [parity, ih, flip, coeff]
    have sw : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
    exact sw _ _ _ _

theorem coeff_mem {i : Nat} {r : Row} (h : coeff i r = true) : i ∈ r := by
  induction r with
  | nil => simp [coeff, parity] at h
  | cons j t ih =>
    by_cases e : i = j
    · simp [e]
    · exact List.mem_cons_of_mem j (ih (by simpa [coeff, parity, show (i == j) = false by simp [e]] using h))

theorem single {rs : Rows} {i : Nat} (x : Bits) (hz : column rs i = []) :
    Agree x (flip x i) rs := by
  intro r hr
  have h := List.filter_eq_nil_iff.mp hz r hr
  simp [flip_parity, Bool.eq_false_iff.mpr h]

theorem double {rs : Rows} {i j : Nat} (x : Bits) (he : column rs i = column rs j) :
    Agree x (flip (flip x i) j) rs := by
  intro r hr
  have eq : coeff i r = coeff j r := by
    have m : r ∈ column rs i ↔ r ∈ column rs j := by rw [he]
    simpa [column, hr] using m
  rw [flip_parity, flip_parity, eq]
  simp

/-- Local acceptance closure for moves on the still available coordinates.
Dictionary may list extra words and may even contain repetitions. -/
def Closed (rs : Rows) (ids : List Nat) (dict : List Bits) : Prop :=
  (∀ x ∈ dict, ∀ i ∈ ids, Agree x (flip x i) rs → flip x i ∈ dict) ∧
  (∀ x ∈ dict, ∀ i ∈ ids, ∀ j ∈ ids,
    Agree x (flip (flip x i) j) rs → flip (flip x i) j ∈ dict)

theorem restrictIds {rs xs ys d} (h : Closed rs xs d) (sub : ys ⊆ xs) : Closed rs ys d :=
  ⟨fun x hx i hi => h.1 x hx i (sub hi),
   fun x hx i hi j hj => h.2 x hx i (sub hi) j (sub hj)⟩

theorem restrictBit {rs xs d i} (h : Closed rs xs d) (hi : i ∉ xs) (v : Bool) :
    Closed rs xs (d.filter (fun x => x i == v)) := by
  constructor
  · intro x hx j hj a
    obtain ⟨hx,hv⟩ := List.mem_filter.mp hx
    have ne : j ≠ i := by intro he; subst j; contradiction
    exact List.mem_filter.mpr ⟨h.1 x hx j hj a, by simpa [flip, show (j == i) = false by simp [ne]] using hv⟩
  · intro x hx j hj k hk a
    obtain ⟨hx,hv⟩ := List.mem_filter.mp hx
    have nj : j ≠ i := by intro he; subst j; contradiction
    have nk : k ≠ i := by intro he; subst k; contradiction
    exact List.mem_filter.mpr ⟨h.2 x hx j hj k hk a, by simpa [flip, show (j == i) = false by simp [nj], show (k == i) = false by simp [nk]] using hv⟩

theorem splitLength (d : List Bits) (i : Nat) :
    (d.filter (fun x => x i == false)).length +
    (d.filter (fun x => x i == true)).length = d.length := by
  induction d with
  | nil => rfl
  | cons x t ih => simp at ih; cases e : x i <;> simp [List.filter, e] <;> omega

/-- Drop at most b coordinates if a nonempty locally closed set fits in 2^b.
At a redundant head both slices are nonempty. Recurse on the smaller one. -/
theorem thin (rs : Rows) (xs : List Nat) (nd : xs.Nodup)
    (d : List Bits) (nonempty : ∃ x, x ∈ d) (h : Closed rs xs d)
    (b : Nat) (cap : d.length ≤ 2^b) :
    ∃ ys : List Nat, ys.Sublist xs ∧ xs.length ≤ ys.length + b ∧
      (ys.map (column rs)).Nodup ∧ [] ∉ ys.map (column rs) := by
  induction xs generalizing d b with
  | nil => exact ⟨[], .slnil, by simp, by simp, by simp⟩
  | cons i xs ih =>
    obtain ⟨hi,nt⟩ := List.nodup_cons.mp nd
    have cl := restrictIds h (ys := xs) (fun _ hm => List.mem_cons_of_mem _ hm)
    by_cases bad : column rs i = [] ∨ column rs i ∈ xs.map (column rs)
    · obtain ⟨x,hx⟩ := nonempty
      have diff : ∃ y ∈ d, y i ≠ x i := by
        rcases bad with h0|hdup
        · exact ⟨_, h.1 x hx i (by simp) (single x h0), by simp [flip]⟩
        · obtain ⟨j,hj,e⟩ := List.mem_map.mp hdup
          have ne : j ≠ i := by intro eq; subst j; contradiction
          exact ⟨_, h.2 x hx i (by simp) j (by simp [hj]) (double x e.symm), by simp [flip, show (j == i) = false by simp [ne]]⟩
      obtain ⟨y,hy,ne⟩ := diff
      have both (v : Bool) : ∃ z, z ∈ d.filter (fun t => t i == v) := by
        by_cases e : x i = v
        · exact ⟨x, List.mem_filter.mpr ⟨hx, by simp [e]⟩⟩
        · have hv : y i = v := by revert ne e; generalize y i = u; generalize x i = t; cases u <;> cases t <;> cases v <;> decide
          exact ⟨y, List.mem_filter.mpr ⟨hy, by simp [hv]⟩⟩
      have len := splitLength d i
      have pos (v : Bool) : 0 < (d.filter (fun t => t i == v)).length := by
        obtain ⟨z,hz⟩ := both v
        exact List.length_pos_of_mem hz
      cases b with
      | zero =>
        have := pos true
        have := pos false
        simp only [Nat.pow_zero] at cap
        omega
      | succ b =>
        rw [Nat.pow_succ] at cap
        have half : ∃ v : Bool, (d.filter (fun t => t i == v)).length ≤ 2^b := by
          by_cases e : (d.filter (fun t => t i == false)).length ≤ 2^b
          · exact ⟨false,e⟩
          · exact ⟨true, by omega⟩
        obtain ⟨v,hv⟩ := half
        obtain ⟨ys,sy,ly,ny,zy⟩ := ih nt _ (both v) (restrictBit cl hi v) b hv
        exact ⟨ys, .cons _ sy, by simp; omega, ny, zy⟩
    · obtain ⟨ys,sy,ly,ny,zy⟩ := ih nt d nonempty cl b cap
      have fresh : column rs i ∉ ys.map (column rs) :=
        fun hm => bad (.inr ((sy.map _).subset hm))
      have nz : column rs i ≠ [] := fun e => bad (.inl e)
      exact ⟨i :: ys, .cons₂ _ sy, by simp; omega,
        by simp [fresh, ny], by simp [Ne.symm nz, zy]⟩


theorem sparse {α : Type} [DecidableEq α] (w : α → Nat) (z bank : List α)
    (nd : z.Nodup) (positive : ∀ i ∈ z, 0 < w i)
    (unit : ∀ i ∈ z, w i = 1 → i ∈ bank) :
    2*z.length ≤ (z.map w).sum + bank.length := by
  induction z generalizing bank with
  | nil => simp
  | cons i t ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    have pos := positive i (by simp)
    have ip := ih (positive := fun j hj => positive j (by simp [hj])) (nd := ht)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    by_cases e : w i = 1
    · have mem := unit i (by simp) e
      have len := List.length_erase_of_mem mem
      have := List.length_pos_of_mem mem
      have use := ip (bank.erase i) (by
        intro j hj eq
        have ne : j ≠ i := by intro h; subst j; contradiction
        exact (List.mem_erase_of_ne ne).mpr (unit j (by simp [hj]) eq))
      omega
    · have := ip bank (fun j hj => unit j (by simp [hj]))
      omega

theorem incl {α : Type} [DecidableEq α] {s t : List α} (h : s.Nodup) (e : s ⊆ t) :
    s.length ≤ t.length := by
  have b := sparse (fun _ => 1) s t h (by simp) (fun i hi _ => e hi)
  have eq : (s.map fun _ => 1).sum = s.length := by
    clear h e b
    induction s <;> simp_all [Nat.add_comm]
  omega

def volume (rs : Rows) (xs : List Nat) := (xs.map (fun i => (column rs i).length)).sum

theorem splitVol (r : Row) (rs : Rows) (xs : List Nat) :
    volume (r :: rs) xs = volume rs xs + (xs.filter (fun i => coeff i r)).length := by
  induction xs with
  | nil => simp [volume]
  | cons a t ih =>
    unfold volume at *
    simp only [List.map_cons, List.sum_cons, ih]
    cases e : coeff a r <;> simp [column, e] <;> omega

theorem volume_le (rs : Rows) (xs : List Nat) (nd : xs.Nodup) : volume rs xs ≤ load rs := by
  induction rs with
  | nil =>
    unfold volume
    induction xs <;> simp_all [load, column]
  | cons r rs ih =>
    have h : (xs.filter (fun i => coeff i r)).length ≤ r.length :=
      incl (List.filter_sublist.nodup nd) (fun _ hm => coeff_mem (List.mem_filter.mp hm).2)
    rw [splitVol, load_cons]; omega

theorem distinct_le (rs : Rows) (xs : List Nat) (nd : xs.Nodup)
    (dist : (xs.map (column rs)).Nodup) (nz : [] ∉ xs.map (column rs)) :
    2*xs.length ≤ load rs + rs.length := by
  have h := sparse List.length (xs.map (column rs)) (rs.map fun r => [r]) dist
      (by
        intro c hc
        cases c with
        | nil => contradiction
        | cons => simp)
      (by
        intro c hc hlen
        obtain ⟨i,_,he⟩ := List.mem_map.mp hc
        obtain ⟨r,hr⟩ := List.length_eq_one_iff.mp hlen
        rw [hr] at he ⊢
        have m : r ∈ column rs i := by simp [he]
        exact List.mem_map.mpr ⟨r,(List.mem_filter.mp m).1,rfl⟩)
  have v := volume_le rs xs nd
  unfold volume at v
  simp only [List.length_map, List.map_map, Function.comp_def] at h
  omega

/-- Section 6, lower bound. The coordinates in ids exclude the patch. -/
theorem lower (rs : Rows) (ids : List Nat) (nd : ids.Nodup)
    (d : List Bits) (ne : ∃ x, x ∈ d) (h : Closed rs ids d)
    (b : Nat) (cap : d.length ≤ 2^b) :
    2*ids.length ≤ load rs + rs.length + 2*b := by
  obtain ⟨ys,sub,len,dist,nz⟩ := thin rs ids nd d ne h b cap
  have := distinct_le rs ys (sub.nodup nd) dist nz
  omega

end Col
end Audit
