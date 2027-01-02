import MCSPAudit.MeanLoss
namespace Audit.Packing
open Program Repair

/-- Both pins change. The flag selects an unchanged (true) or changed (false) output. -/
def two (same : Bool) : List Op → Bits → Bits → Nat
  | [],_,_ => 0
  | g::p,x,y =>
    let t := out g x ^^ out g y
    ((x g.left.src ^^ y g.left.src) && (x g.right.src ^^ y g.right.src) &&
      (if same then !t else t)).toNat + two same p (step g x) (step g y)

theorem pin_split (l r t : Bool) (ok : l=false → r=false → t=false) :
    l.toNat+r.toNat=t.toNat+((l^^r)&& !t).toNat+((l&&r)&&t).toNat+
      2*((l&&r)&& !t).toNat := by
  cases l <;> cases r <;> cases t <;> simp_all

theorem incidence_split (p : List Op) (x y : Bits) :
    incidence p x y = changes p x y + L p x y + two false p x y + 2*two true p x y := by
  induction p generalizing x y with
  | nil => rfl
  | cons g p ih =>
    have aux : ∀ a b : Bool, (a == b) = !(a ^^ b) := by decide
    have h := pin_split (x g.left.src ^^ y g.left.src) (x g.right.src ^^ y g.right.src)
      (out g x ^^ out g y) (by intro l r; simp at l r; simp [out,l,r])
    rw [incidence,changes,L,two,two,ih]
    unfold lost costIn diff
    rw [aux]
    simp only [out, Bool.false_eq_true, if_false, if_true] at h ⊢
    omega

/-- Section 3 with m = two false and e = two true. Disjointness is per corner. -/
theorem packing_lemma (o : Wire) (p : List Op) (x y : Bits) (ids : List Nat)
    (nd : ids.Nodup) (dom : ∀ i, x i ≠ y i → i ∈ ids) (equal : run o p y = run o p x) :
    ∃ rs xs ys, PairMoves o p x y ids rs xs ys ∧
      2*dist ids x y ≤ two false p x y + 2*two true p x y + xs.length + ys.length ∧
      traceSep p x (xs.map (fun d => mix false d id x y)) ∧
      traceSep p y (ys.map (fun d => mix true d id x y)) := by
  obtain ⟨rs,xs,ys,h⟩ := pack_pair o p x y ids nd dom equal
  refine ⟨rs,xs,ys,h,?_,h.trace false xs h.left.sep h.left.good,
    h.trace true ys h.right.sep h.right.good⟩
  have := h.budget
  rw [incidence_split] at this
  omega
end Audit.Packing
