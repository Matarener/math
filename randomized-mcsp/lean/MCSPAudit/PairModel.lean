import MCSPAudit.NormalizePair
namespace Audit.Packing
open Program Repair Classical

def extend (v : List Nat) (g : Op) (x y : Bits) (z : Nat) :=
  if out g x = out g y then v else z::v

def domain (x y : Bits) (f : Nat → Nat) (v : List Nat) :=
  ∀ i, x i ≠ y i → f i ∈ v

def vanishes (d : Bits) (v : List Nat) := ∀ i ∈ v, d i = false

theorem fresh (v : List Nat) : ∃ z, z ∉ v := by
  have aux (i : Nat) (h : i ∈ v) : i ≤ v.sum := by
    induction v with
    | nil => contradiction
    | cons a v ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl|e
      · omega
      · have := ih e; omega
  exact ⟨v.sum+1,fun h => by have := aux _ h; omega⟩

theorem next_domain (g : Op) (x y : Bits) (f : Nat → Nat) (v : List Nat) (z : Nat)
    (h : domain x y f v) :
    domain (step g x) (step g y) (update g f z) (extend v g x y z) := by
  intro i ne
  have eq (u : Bits) : step g u = write u g.dst (out g u) := rfl
  by_cases e : i = g.dst
  · simp only [eq,write,e,if_true] at ne
    simp [extend,update,e,ne]
  · simp only [eq,write,if_neg e] at ne
    have := h i ne
    unfold extend
    split <;> simp [update,e,this]

theorem next_zero (g : Op) (x y : Bits) (f : Nat → Nat) (v : List Nat) (z : Nat)
    (h : domain x y f v) (c : Bool) (d : Bits) (a : solves c (block g x y f z) d)
    (e : vanishes d v) : vanishes d (extend v g x y z) := by
  have eq : mix c d f x y = if c then y else x := by
    funext i
    by_cases b : x i = y i
    · cases c <;> simp [mix,pick,b]
    · cases c <;> simp [mix,pick,e _ (h i b)]
  unfold extend
  split
  · exact e
  next ne =>
    have t := next_value g x y f z c d a
    rw [eq] at t
    have hz : d z = false := by
      cases c <;> cases k : d z <;> simp [k,pick] at t ⊢ <;> grind
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hz
    · exact e i hi

/-- Disjointness on executed gate occurrences, including overwritten registers. -/
def traceSep : List Op → Bits → List Bits → Prop
  | [],_,_ => True
  | g::p,a,us => us.countP (fun u => out g u ^^ out g a) ≤ 1 ∧
      traceSep p (step g a) (us.map (step g))

structure Model (o : Wire) (p : List Op) (x y : Bits) (f : Nat → Nat)
    (v w : List Nat) (rs : Rules) : Prop where
  nd : w.Nodup
  len : w.length = v.length + changes p x y
  count : rs.length ≤ p.length
  cost : (pins rs).length + L p x y = incidence p x y + changes p x y
  project : ∀ c d, solves c rs d → run o p (mix c d f x y) = run o p x
  rooted : ∀ c d, solves c rs d → vanishes d v → vanishes d w
  trace : ∀ c ms, disj ms → (∀ d ∈ ms, solves c rs d) →
    traceSep p (if c then y else x) (ms.map (fun d => mix c d f x y))

theorem buildModel (o : Wire) (p : List Op) (x y : Bits) (f : Nat → Nat) (v : List Nat)
    (nd : v.Nodup) (dom : domain x y f v) (equal : run o p y = run o p x) :
    ∃ w rs, Model o p x y f v w rs := by
  induction p generalizing x y v f with
  | nil =>
    refine ⟨v,[],nd,rfl,Nat.le_refl _,rfl,?_,fun _ _ _ e => e,fun _ _ _ _ => trivial⟩
    intro c d _
    simp [run,Wire.read] at equal
    simp [run,Wire.read,mix,pick,equal]
  | cons g p ih =>
    obtain ⟨z,hz⟩ := fresh v
    have hn : (extend v g x y z).Nodup := by unfold extend; split <;> simp [nd,hz]
    obtain ⟨w,rs,b⟩ := ih _ _ _ _ hn (next_domain g x y f v z dom) equal
    have pair {c d} (h : solves c (block g x y f z ++ rs) d) :
        solves c (block g x y f z) d ∧ solves c rs d :=
      ⟨fun r hr => h r (List.mem_append_left _ hr),fun r hr => h r (List.mem_append_right _ hr)⟩
    refine ⟨w,block g x y f z ++ rs,b.nd,?_,?_,?_,?_,?_,?_⟩
    · have l := b.len
      rw [changes]
      have a : (extend v g x y z).length = v.length + diff (out g x) (out g y) := by
        unfold extend diff
        cases out g x <;> cases out g y <;> simp
      rw [a] at l; omega
    · have l := b.count
      have k : (block g x y f z).length ≤ 1 := by
        unfold block spec; split <;> split <;> simp
      rw [List.length_append,List.length_cons]; omega
    · have l := b.cost
      have k := block_cost g x y f z
      have a : pins (block g x y f z ++ rs) = pins (block g x y f z) ++ pins rs :=
        List.flatMap_append
      rw [a,List.length_append,L,changes,incidence]; omega
    · intro c d h
      rw [run,run,step_mix _ _ _ _ _ _ _ (pair h).1]
      exact b.project c d (pair h).2
    · intro c d h e
      exact b.rooted c d (pair h).2 (next_zero _ _ _ _ _ _ dom c d (pair h).1 e)
    · intro c ms sep ok
      have eq (d) (hd : d ∈ ms) := (pair (ok d hd)).1
      rw [traceSep]
      constructor
      · rw [List.countP_map]
        refine Nat.le_trans (counting ms _ (fun d => d z) ?_) (sep z)
        intro d hd e
        change (out g (mix c d f x y) ^^ out g (if c then y else x)) = true at e
        rw [next_value _ _ _ _ _ _ _ (eq d hd)] at e
        cases h : d z <;> cases c <;> simp [pick,h] at e ⊢
      · rw [List.map_map]
        have he : ms.map (step g ∘ fun d => mix c d f x y) =
            ms.map (fun d => mix c d (update g f z) (step g x) (step g y)) :=
          List.map_congr_left (fun d hd => step_mix _ _ _ _ _ _ _ (eq d hd))
        rw [he,show step g (if c then y else x) = (if c then step g y else step g x) by cases c <;> rfl]
        exact b.trace c ms sep (fun d hd => (pair (ok d hd)).2)

def dist (ids : List Nat) (x y : Bits) := ids.countP (fun i => x i ^^ y i)
def changed (ids : List Nat) (x y : Bits) := ids.filter (fun i => x i ^^ y i)

structure PairMoves (o : Wire) (p : List Op) (x y : Bits) (ids : List Nat)
    (rs : Rules) (xs ys : List Bits) : Prop where
  left : Pack (changed ids x y) rs false xs
  right : Pack (changed ids x y) rs true ys
  count : rs.length ≤ p.length
  budget : 2*dist ids x y + changes p x y + L p x y ≤
    incidence p x y + xs.length + ys.length
  project : ∀ c d, solves c rs d → run o p (mix c d id x y) = run o p x
  trace : ∀ c ms, disj ms → (∀ d ∈ ms, solves c rs d) →
    traceSep p (if c then y else x) (ms.map (fun d => mix c d id x y))

theorem pack_pair (o : Wire) (p : List Op) (x y : Bits) (ids : List Nat)
    (nd : ids.Nodup) (dom : ∀ i, x i ≠ y i → i ∈ ids) (equal : run o p y = run o p x) :
    ∃ rs xs ys, PairMoves o p x y ids rs xs ys := by
  let v := changed ids x y
  have hv : domain x y id v := by
    intro i h; exact List.mem_filter.mpr ⟨dom _ h,by simp [h]⟩
  obtain ⟨w,rs,m⟩ := buildModel o p x y id v (nd.filter _) hv equal
  obtain ⟨xs,ys,a,b,lo⟩ := packing w m.nd rs
  have restrict {c ms} (q : Pack w rs c ms) : Pack v rs c ms := by
    refine ⟨q.sep,q.good,?_⟩
    intro d hd
    apply Classical.byContradiction
    intro nh
    have e : vanishes d v := by
      intro i hi
      exact Bool.eq_false_iff.mpr (fun h => nh ⟨i,hi,h⟩)
    obtain ⟨i,hi,h⟩ := q.hit d hd
    exact Bool.noConfusion ((m.rooted c d (q.good d hd) e i hi).symm.trans h)
  refine ⟨rs,xs,ys,restrict a,restrict b,m.count,?_,m.project,m.trace⟩
  have len := m.len
  have cost := m.cost
  have : dist ids x y = v.length := List.countP_eq_length_filter
  omega
end Audit.Packing
