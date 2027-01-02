import MCSPAudit.Cut
/-! Size cuts are made at non-root subtrees before both children are joined. -/
namespace Audit.Cut
open Program

structure Chunk where
  root : Raw
  more : Grove

def detach (B : Nat) (c : Chunk) : Chunk :=
  if B ≤ c.root.tags.length then
    let b : Link := ⟨fun x => c.root.eval x x x, none⟩
    ⟨.stop b, (c.root,b) :: c.more⟩
  else c

def chop (B : Nat) : Raw → Chunk
  | .node i g l r =>
    let a := detach B (chop B l)
    let b := detach B (chop B r)
    ⟨.node i g a.root b.root, a.more ++ b.more⟩
  | t => ⟨t,[]⟩

def Bounded (B : Nat) (ts : Grove) := ∀ t ∈ ts, t.1.tags.length < 2*B

theorem bounded_app (B : Nat) (a b : Grove) :
    Bounded B (a++b) ↔ Bounded B a ∧ Bounded B b := by
  simp only [Bounded,List.mem_append,or_imp,forall_and]

theorem sat_app (x y s : Bits) (a b : Grove) :
    Sat x y s (a++b) ↔ Sat x y s a ∧ Sat x y s b := by
  simp only [Sat,List.mem_append,or_imp,forall_and]

theorem inv_app (a b : Grove) :
    inventory (a ++ b) = inventory a ++ inventory b := by simp [inventory]

structure Safe (B : Nat) (t : Raw) (c : Chunk) : Prop where
  perm : (c.root.tags ++ inventory c.more).Perm t.tags
  len : c.root.tags.length < 2*B
  sizes : Bounded B c.more
  paid : B*c.more.length ≤ (inventory c.more).length
  self : ∀ x, Sat x x x c.more
  agree : ∀ x y, Sat x y y c.more → c.root.eval x y y = t.eval x y y

theorem safe_detach {B : Nat} (pos : 0 < B) {t : Raw} {c : Chunk} (h : Safe B t c) :
    Safe B t (detach B c) ∧ (detach B c).root.tags.length < B := by
  unfold detach
  split
  next he =>
    refine ⟨⟨h.perm,?_,?_,?_,?_,?_⟩,pos⟩
    · exact Nat.mul_pos (by decide) pos
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact h.len
      · exact h.sizes _ hp
    · change B*(c.more.length+1) ≤ (c.root.tags ++ inventory c.more).length
      rw [Nat.mul_succ, List.length_append]
      have := h.paid
      omega
    · intro x p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · rfl
      · exact h.self x p hp
    · intro x y a
      have first := a _ List.mem_cons_self
      exact first.symm.trans (h.agree x y (fun p hp => a p (List.mem_cons_of_mem _ hp)))
  next he => exact ⟨h,by omega⟩

theorem join_safe {B : Nat} {l r : Raw} {a b : Chunk}
    (i : Nat) (g : Op)
    (ha : Safe B l a ∧ a.root.tags.length < B)
    (hb : Safe B r b ∧ b.root.tags.length < B) :
    Safe B (.node i g l r) ⟨.node i g a.root b.root,a.more ++ b.more⟩ := by
  constructor
  · simp only [Raw.tags,inv_app,List.cons_append]
    apply List.Perm.cons
    apply List.Perm.trans _ (ha.1.perm.append hb.1.perm)
    apply List.perm_iff_count.mpr
    intro t
    simp only [List.count_append]; omega
  · simp only [Raw.tags,List.length_cons,List.length_append]; omega
  · exact (bounded_app ..).mpr ⟨ha.1.sizes,hb.1.sizes⟩
  · simp only [inv_app,List.length_append,Nat.mul_add]
    exact Nat.add_le_add ha.1.paid hb.1.paid
  · exact fun x => (sat_app ..).mpr ⟨ha.1.self x,hb.1.self x⟩
  · intro x y h
    obtain ⟨hl,hr⟩ := (sat_app ..).mp h
    simp only [Raw.eval,ha.1.agree x y hl,hb.1.agree x y hr]

theorem chop_safe {B : Nat} (pos : 0 < B) (t : Raw) : Safe B t (chop B t) := by
  induction t with
  | node i g l r il ir => exact join_safe i g (safe_detach pos il) (safe_detach pos ir)
  | reg _ | stop _ =>
    constructor <;> simp [chop,Raw.tags,inventory,Bounded,Sat,pos]

def pieces (B : Nat) (p : Piece) : Grove :=
  let c := chop B p.1
  (c.root,p.2) :: c.more
def splitAll (B : Nat) (ts : Grove) := ts.flatMap (pieces B)

structure SplitSpec (B : Nat) (ts us : Grove) : Prop where
  perm : (inventory us).Perm (inventory ts)
  small : Bounded B us
  budget : B*us.length ≤ B*ts.length + (inventory ts).length
  self : ∀ x, Sat x x x ts → Sat x x x us
  recover : ∀ x y, Sat x y y us → Sat x y y ts

theorem split_spec {B : Nat} (pos : 0 < B) (ts : Grove) :
    SplitSpec B ts (splitAll B ts) := by
  induction ts with
  | nil => constructor <;> simp [splitAll,inventory,Bounded,Sat]
  | cons p ts ih =>
    let c := chop B p.1
    have hc : Safe B p.1 c := chop_safe pos p.1
    change SplitSpec B (p :: ts) (((c.root,p.2) :: c.more) ++ splitAll B ts)
    constructor
    · rw [inv_app]
      exact hc.perm.append ih.perm
    · refine (bounded_app ..).mpr ⟨?_,ih.small⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hc.len
      · exact hc.sizes _ ha
    · have e := hc.perm.length_eq
      rw [List.length_append] at e
      have := hc.paid
      have := ih.budget
      change B*_ ≤ B*_ + (p.1.tags ++ inventory ts).length
      simp only [List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · intro x h
      refine (sat_app ..).mpr ⟨?_,ih.self x (fun a ha => h a (List.mem_cons_of_mem _ ha))⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact (hc.agree x x (hc.self x)).trans (h p List.mem_cons_self)
      · exact hc.self x _ ha
    · intro x y h a ha
      obtain ⟨first,rest⟩ := (sat_app ..).mp h
      rcases List.mem_cons.mp ha with rfl|ha
      · have e := hc.agree x y (fun z hz => first z (List.mem_cons_of_mem _ hz))
        exact e.symm.trans (first _ List.mem_cons_self)
      · exact ih.recover x y rest a ha
end Audit.Cut
