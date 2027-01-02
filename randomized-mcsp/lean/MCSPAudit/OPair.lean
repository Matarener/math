import MCSPAudit.OTie
namespace Audit.O11
open Program Cut Packing Repair
open Classical
def upd (g : Inst) (f : Nat → Nat) (z : Nat) : Nat → Nat :=
  fun i => if i = g.dst then z else f i

theorem mix_step (g : Inst) (x y : Bits) (f : Nat → Nat) (z : Nat) (c : Bool)
    (d : Bits) (h : solves c (rules g x y f z) d) :
    tick g (mix c d f x y) = mix c d (upd g f z) (tick g x) (tick g y) := by
  funext j
  by_cases e : j = g.dst <;> simp [tick,write,mix,upd,e]
  exact next_val g x y f z c d h

def grow (v : List Nat) (g : Inst) (x y : Bits) (z : Nat) :=
  if val g x = val g y then v else z::v

theorem dom_next (g : Inst) (x y : Bits) (f : Nat → Nat) (v : List Nat) (z : Nat)
    (h : domain x y f v) :
    domain (tick g x) (tick g y) (upd g f z) (grow v g x y z) := by
  intro i ne
  have eq (u : Bits) : tick g u = write u g.dst (val g u) := rfl
  by_cases e : i = g.dst
  · simp only [eq,write,e,if_true] at ne
    simp [grow,upd,e,ne]
  · simp only [eq,write,if_neg e] at ne
    have := h i ne
    unfold grow
    split <;> simp [upd,e,this]

theorem root_next (g : Inst) (x y : Bits) (f : Nat → Nat) (v : List Nat) (z : Nat)
    (h : domain x y f v) (c : Bool) (d : Bits) (a : solves c (rules g x y f z) d)
    (e : vanishes d v) : vanishes d (grow v g x y z) := by
  have eq : mix c d f x y = if c then y else x := by
    funext i
    by_cases b : x i = y i
    · cases c <;> simp [mix,pick,b]
    · cases c <;> simp [mix,pick,e _ (h i b)]
  unfold grow
  split
  · exact e
  next ne =>
    have t := next_val g x y f z c d a
    rw [eq] at t
    have hz : d z = false := by
      cases c <;> cases k : d z <;> simp [k,pick] at t ⊢ <;> grind
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hz
    · exact e i hi

structure Network (o : Wire) (p : Prog) (x y : Bits) (f : Nat → Nat)
    (v w : List Nat) (rs : Rules) : Prop where
  nd : w.Nodup
  len : w.length = v.length + changedOut p x y
  count : rs.length ≤ S p + arity p
  cost : (Packing.pins rs).length + O11.losses p x y ≤ Dcost p x y + changedOut p x y + excess p
  project : ∀ c d, solves c rs d → eval o p (mix c d f x y) = eval o p x
  rooted : ∀ c d, solves c rs d → vanishes d v → vanishes d w

theorem buildNetwork (o : Wire) (p : Prog) (x y : Bits) (f : Nat → Nat) (v : List Nat)
    (nd : v.Nodup) (dom : domain x y f v) (equal : eval o p y = eval o p x) :
    ∃ w rs, Network o p x y f v w rs := by
  induction p generalizing x y v f with
  | nil =>
    refine ⟨v,[],nd,rfl,Nat.le_refl _,Nat.le_refl _,?_,fun _ _ _ e => e⟩
    intro c d _
    simp [eval,Wire.read] at equal
    simp [eval,Wire.read,mix,pick,equal]
  | cons g p ih =>
    obtain ⟨z,hz⟩ := fresh v
    have hn : (grow v g x y z).Nodup := by unfold grow; split <;> simp [nd,hz]
    obtain ⟨w,rs,b⟩ := ih _ _ _ _ hn (dom_next g x y f v z dom) equal
    have pair {c d} (h : solves c (rules g x y f z ++ rs) d) :
        solves c (rules g x y f z) d ∧ solves c rs d :=
      ⟨fun r hr => h r (List.mem_append_left _ hr),fun r hr => h r (List.mem_append_right _ hr)⟩
    refine ⟨w,rules g x y f z ++ rs,b.nd,?_,?_,?_,?_,?_⟩
    · have l := b.len
      rw [changedOut]
      have a : (grow v g x y z).length = v.length + diff (val g x) (val g y) := by
        unfold grow diff
        cases val g x <;> cases val g y <;> simp
      rw [a] at l; omega
    · have l := b.count
      have k := (rule_budget g x y f z).1
      have t := (fees g p).2.1
      rw [List.length_append]
      cases g with
      | bin a => simp [Inst.args,queries] at k t ⊢; omega
      | ask q => have := q.pos; simp [Inst.args,queries] at k t ⊢; omega
    · have l := b.cost
      have k := (rule_budget g x y f z).2
      have a : Packing.pins (rules g x y f z ++ rs) = Packing.pins (rules g x y f z) ++ Packing.pins rs :=
        List.flatMap_append
      rw [a,List.length_append,O11.losses,changedOut,Dcost,(fees g p).1]; omega
    · intro c d h
      rw [eval,eval,mix_step _ _ _ _ _ _ _ (pair h).1]
      exact b.project c d (pair h).2
    · intro c d h e
      exact b.rooted c d (pair h).2 (root_next _ _ _ _ _ _ dom c d (pair h).1 e)

structure Moves2 (o : Wire) (p : Prog) (x y : Bits) (ids : List Nat)
    (rs : Rules) (xs ys : List Bits) : Prop where
  left : Pack (changed ids x y) rs false xs
  right : Pack (changed ids x y) rs true ys
  count : rs.length ≤ S p + arity p
  budget : 2*dist ids x y + changedOut p x y + O11.losses p x y ≤
    Dcost p x y + excess p + xs.length + ys.length
  project : ∀ c d, solves c rs d → eval o p (mix c d id x y) = eval o p x

theorem pack_both (o : Wire) (p : Prog) (x y : Bits) (ids : List Nat)
    (nd : ids.Nodup) (dom : ∀ i, x i ≠ y i → i ∈ ids) (equal : eval o p y = eval o p x) :
    ∃ rs xs ys, Moves2 o p x y ids rs xs ys := by
  let v := changed ids x y
  have hv : domain x y id v := by
    intro i h; exact List.mem_filter.mpr ⟨dom _ h,by simp [h]⟩
  obtain ⟨w,rs,m⟩ := buildNetwork o p x y id v (nd.filter _) hv equal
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
  refine ⟨rs,xs,ys,restrict a,restrict b,m.count,?_,m.project⟩
  have len := m.len
  have cost := m.cost
  have : dist ids x y = v.length := List.countP_eq_length_filter
  omega
theorem pair (o : Wire) (p : Prog) (x y : Bits) (ids P : List Nat) (A : List Bits)
    (R b s : Nat) (nd : ids.Nodup) (dom : ∀ i, x i ≠ y i → i ∈ ids)
    (hx : x ∈ A) (hy : y ∈ A) (ax : eval o p x = true) (ay : eval o p y = true)
    (loc : ShortLocal A ids P R (fun z => eval o p z = true))
    (cap : A.length < 2^(b+1)) (sq : 2*(S p + arity p)*b < (s+1)*(s+1)) :
    2*dist ids x y + changedOut p x y + O11.losses p x y ≤
      Dcost p x y + excess p + K ids.length P.length R b s := by
  obtain ⟨rs,xs,ys,m⟩ := pack_both o p x y ids nd dom (ay.trans ax.symm)
  have bound (c : Bool) (us : List Bits) (pk : Pack (changed ids x y) rs c us) :
      us.length ≤ ids.length/(R+1) + P.length + b + s := by
    apply corner_bound x y ids P A R b (S p + arity p) s (fun z => eval o p z = true)
      rs c us dom pk m.count _ loc (fun d hd => (m.project c d hd).trans ax) cap sq
    cases c
    · exact hx
    · exact hy
  have := bound _ _ m.left
  have := bound _ _ m.right
  have := m.budget
  unfold K; omega

end Audit.O11
