import MCSPAudit.Ledger
namespace Audit.Repair
open Cut Program
open Audit.Guards (Pair)

def mass : View → Nat
  | .flat _ => 0
  | .active m _ => m.marks

theorem grow_mass (z : Step) (m : Marked) : (grow z m).marks = m.marks := by
  cases m <;> rfl

@[simp] theorem flip_mass (v : View) (k : Bool) : mass (v.flip k) = mass v := by
  cases v <;> rfl

noncomputable def joinV (g : Op) (a b : View) : View :=
  (merge g.isAnd (a.flip g.left.sign) (b.flip g.right.sign)).1.flip g.neg

noncomputable def formal : Raw → View
  | .reg j => .flat (.var j)
  | .stop b => match b.guess with
    | none => .active (.pin [] false) false
    | some w => .flat (Cut.signed (.var w.src) w.sign)
  | .node _ g l r => joinV g (formal l) (formal r)

noncomputable def actual (x : Bits) (t : Raw) : View := (lower x t).v

noncomputable def here (g : Op) : View → View → List Pair
  | .flat l, .flat r =>
    if mass (joinV g (.flat l) (.flat r)) = 0 then []
    else [(Cut.signed l g.left.sign,Cut.signed r g.right.sign)]
  | _, _ => []

noncomputable def pairs : Raw → List Pair
  | .node _ g l r => here g (formal l) (formal r) ++ pairs l ++ pairs r
  | _ => []
noncomputable def firsts (ts : Grove) := ts.flatMap (fun p => pairs p.1)

theorem join_val (g : Op) (l r : View) (y : Bits) :
    (joinV g l r).eval y = applyGate g (l.eval y) (r.eval y) := by
  rw [joinV,View.flip_val,(merge_spec ..).1,View.flip_val,View.flip_val]
  rfl

theorem flat_mass (k : Bool) (l r : Side) : mass (flatPair k l r).1 ≤ 1 := by
  unfold flatPair
  split
  · split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem join_mass (g : Op) (l r : View) :
    mass (joinV g l r) = mass l + mass r + (here g l r).length := by
  cases l with
  | flat s =>
    cases r with
    | flat t =>
      have h := flat_mass g.isAnd (Cut.signed s g.left.sign) (Cut.signed t g.right.sign)
      simp only [here,joinV,flip_mass]
      change mass (flatPair g.isAnd (Cut.signed s g.left.sign) (Cut.signed t g.right.sign)).1 =
        0 + 0 + (if mass (flatPair g.isAnd (Cut.signed s g.left.sign) (Cut.signed t g.right.sign)).1 = 0 then ([] : List Pair) else [(Cut.signed s g.left.sign,Cut.signed t g.right.sign)]).length
      split <;> simp only [List.length_nil,List.length_cons] <;> omega
    | active => simp [joinV,View.flip,merge,mass,extendM,grow_mass,here]
  | active =>
    cases r <;> simp [joinV,View.flip,merge,mass,extendM,grow_mass,here,Marked.marks]

theorem original_count (x : Bits) (t : Raw) :
    mass (formal t) = pins.tree x x x x t + (pairs t).length := by
  induction t with
  | reg => rfl
  | stop b => cases e : b.guess <;> simp [formal,pairs,Meter.tree,pins,pin,e,mass,Marked.marks]
  | node i g l r il ir =>
    simp only [formal,pairs,join_mass,List.length_append] 
    rw [Meter.tree,il,ir]
    simp only [pins,zeroGate]
    omega

theorem mark_pos (m : Marked) : 0 < m.marks := by
  induction m <;> simp only [Marked.marks] <;> omega

theorem zero_flat (v : View) (h : mass v = 0) : ∃ s, v = .flat s := by
  cases v with
  | flat a => exact ⟨a,rfl⟩
  | active m b => exact False.elim ((Nat.ne_of_gt (mark_pos m)) h)

def bad (x : Bits) (t : Raw) := (inputs x).tree x x x x t
theorem bad_node (x : Bits) (i : Nat) (g : Op) (l r : Raw) :
    bad x (.node i g l r) = bad x l + bad x r := by simp [bad,inputs,Meter.tree,zeroGate]

theorem no_change (x : Bits) (t : Raw) :
    (∀ s, actual x t = .flat s → formal t = .flat s ∧ bad x t = 0) ∧
    (∀ s, formal t = .flat s → bad x t = 0 → actual x t = .flat s) := by
  induction t with
  | reg => exact ⟨fun _ h => ⟨h,rfl⟩,fun _ h _ => h⟩
  | stop b =>
    cases h : b.guess with
    | none => simp [formal,actual,lower,Link.leaf,h]
    | some w =>
      by_cases e : w.read x = b.truth x <;>
        simp [formal,actual,lower,Link.leaf,h,bad,inputs,Meter.tree,err,e]
  | node i g l r il ir =>
    have en : actual x (.node i g l r) = joinV g (actual x l) (actual x r) := rfl
    rw [en,formal,bad_node]
    constructor
    · intro s h
      have hh := join_mass g (actual x l) (actual x r)
      rw [h,mass] at hh
      obtain ⟨u,hu⟩ := zero_flat (actual x l) (by omega)
      obtain ⟨v,hv⟩ := zero_flat (actual x r) (by omega)
      obtain ⟨el,bl⟩ := il.1 u hu
      obtain ⟨er,br⟩ := ir.1 v hv
      rw [el,er,← hu,← hv,bl,br]
      exact ⟨h,rfl⟩
    · intro s h e
      have hh := join_mass g (formal l) (formal r)
      rw [h,mass] at hh
      obtain ⟨u,hu⟩ := zero_flat (formal l) (by omega)
      obtain ⟨v,hv⟩ := zero_flat (formal r) (by omega)
      rw [il.2 u hu (by omega),ir.2 v hv (by omega),← hu,← hv]
      exact h

theorem mark_budget (x : Bits) (t : Raw) :
    mass (actual x t) ≤ mass (formal t) + bad x t := by
  induction t with
  | reg => exact Nat.le_refl _
  | stop b =>
    cases h : b.guess with
    | none => simp [actual,lower,Link.leaf,formal,h,mass,Marked.marks]
    | some w =>
      by_cases e : w.read x = b.truth x <;>
        simp [formal,actual,lower,Link.leaf,h,bad,inputs,Meter.tree,err,e,mass,Marked.marks]
  | node i g l r il ir =>
    have bound : (here g (actual x l) (actual x r)).length ≤
        (here g (formal l) (formal r)).length := by
      cases a : actual x l with
      | active => exact Nat.zero_le _
      | flat s =>
        cases b : actual x r with
        | active => exact Nat.zero_le _
        | flat t => simp only [((no_change x l).1 s a).1,((no_change x r).1 t b).1, Nat.le_refl]
    change mass (joinV g (actual x l) (actual x r)) ≤ _
    rw [formal,join_mass,join_mass,bad_node]
    omega
end Audit.Repair
