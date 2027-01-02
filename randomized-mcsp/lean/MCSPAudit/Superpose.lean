import MCSPAudit.Selection
namespace Audit.Packing
open Program Classical

def weight (ids : List Nat) (d : Bits) := ids.countP d

structure ShortLocal (A : List Bits) (ids P : List Nat) (R : Nat) (accept : Bits → Prop) : Prop where
  step : ∀ a ∈ A, ∀ b, dist ids a b ≤ R → (∀ i ∈ P, a i = b i) →
    (∀ i, i ∉ ids → a i = b i) → accept b → b ∈ A

def light (ids P : List Nat) (R : Nat) (d : Bits) :=
  weight ids d ≤ R ∧ vanishes d P

theorem superpose (c : Bool) (r : Rule) (a d : Bits) (ha : r.ok c a) (hd : r.ok c d)
    (sep : r.touch a = true → r.touch d = false) : r.ok c (add a d) := by
  cases r with
  | eq i j => simp only [Rule.ok,add] at *; rw [ha,hd]
  | bin z i j k =>
    simp only [Rule.ok,Rule.touch,add] at *
    rw [ha,hd]
    have aux : ∀ x y u v : Bool, ((x || y) = true → (u || v) = false) →
        (op c k x y ^^ op c k u v) = op c k (x ^^ u) (y ^^ v) := by
      cases c <;> cases k <;> decide
    exact aux _ _ _ _ sep

theorem flip_dist (ids : List Nat) (c : Bool) (a d x y : Bits) :
    dist ids (mix c a id x y) (mix c (add a d) id x y) ≤ weight ids d := by
  apply counting
  intro i _ h
  by_cases e : d i = true
  · exact e
  · simp [mix,add,e] at h

theorem local_slice {A ids P R acc} (h : ShortLocal A ids P R acc) (i : Nat)
    (f : Bool → Bool) :
    ShortLocal (A.filter (fun z => f (z i))) ids (i::P) R acc := by
  constructor
  intro a ha b le eq fixed ok
  obtain ⟨m,e⟩ := List.mem_filter.mp ha
  exact List.mem_filter.mpr ⟨h.step a m b le
    (fun j hj => eq j (List.mem_cons_of_mem _ hj)) fixed ok,by rw [← eq i List.mem_cons_self]; exact e⟩

def apart (a : Bits) (rs : Rules) (ms : List Bits) :=
  ∀ r ∈ rs, r.touch a = true → ∀ d ∈ ms, r.touch d = false

theorem separate {α : Type} {f : α → Bool} {a : α} {xs : List α}
    (h : (a::xs).countP f ≤ 1) (e : f a = true) : ∀ d ∈ xs, f d = false := by
  rw [List.countP_cons,if_pos e] at h
  exact fun d hd => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp (show xs.countP f = 0 by omega) d hd)

theorem dictionary (x y : Bits) (ids : List Nat) (R : Nat) (acc : Bits → Prop)
    (c : Bool) (rs : Rules) (ms : List Bits)
    (dom : ∀ i, x i ≠ y i → i ∈ ids)
    (force : ∀ d, solves c rs d → acc (mix c d id x y))
    (pack : Pack (changed ids x y) rs c ms) (clean : compatible rs ms)
    (A : List Bits) (P : List Nat) (loc : ShortLocal A ids P R acc)
    (short : ∀ d ∈ ms, light ids P R d)
    (a : Bits) (ok : solves c rs a) (sep : apart a rs ms) (mem : mix c a id x y ∈ A) :
    2^ms.length ≤ A.length := by
  induction ms generalizing A P a with
  | nil => simpa using List.length_pos_of_mem mem
  | cons d ms ih =>
    have tail := pack.sub (List.Sublist.cons d (List.Sublist.refl ms))
    have co : compatible rs ms := by
      intro r hr
      have h := clean r hr
      rw [List.countP_cons] at h
      omega
    obtain ⟨i,hi,di⟩ := pack.hit d List.mem_cons_self
    have diffxy := (List.mem_filter.mp hi).2
    have dd := short d List.mem_cons_self
    have sh : ∀ u ∈ ms, light ids (i::P) R u := by
      intro u hu
      have k := short u (List.mem_cons_of_mem _ hu)
      refine ⟨k.1,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact separate (pack.sep _) di u hu
      · exact k.2 j hj
    have ok' : solves c rs (add a d) := fun r hr => superpose c r a d (ok r hr)
      (pack.good d List.mem_cons_self r hr) (fun e => sep r hr e d List.mem_cons_self)
    have ne : mix c a id x y i ≠ mix c (add a d) id x y i := by
      simp only [mix,id_eq,add,di]
      have aux : ∀ c b u v : Bool, (u ^^ v) = true →
        pick c b u v ≠ pick c (b ^^ true) u v := by decide
      exact aux _ _ _ _ diffxy
    have mem' := loc.step _ mem _ (Nat.le_trans (flip_dist ids c a d x y) dd.1) (by
      intro j hj; simp [mix,add,dd.2 j hj]) (by
      intro j hj
      have h : x j = y j := Classical.byContradiction (fun e => hj (dom j e))
      simp [mix,pick,h]) (force _ ok')
    have sa : apart a rs ms := fun r hr e u hu => sep r hr e u (List.mem_cons_of_mem _ hu)
    have sb : apart (add a d) rs ms := by
      intro r hr e u hu
      by_cases k : r.touch a = true
      · exact sa r hr k u hu
      have b : r.touch d = true := by
        cases r <;> simp [Rule.touch,add] at e k ⊢ <;> grind
      exact separate (clean r hr) b u hu
    let f := fun b => b == mix c a id x y i
    have first := ih tail co _ _ (local_slice loc i f) sh a ok sa
      (List.mem_filter.mpr ⟨mem,by simp [f]⟩)
    have second := ih tail co _ _ (local_slice loc i (fun b => !f b)) sh _ ok' sb
      (List.mem_filter.mpr ⟨mem',by simp [f,Ne.symm ne]⟩)
    have n := (List.filter_append_perm (fun z : Bits => f (z i)) A).length_eq
    rw [List.length_append] at n
    rw [List.length_cons,Nat.pow_succ]
    omega
end Audit.Packing
