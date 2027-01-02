import MCSPAudit.CodeColumns
namespace Audit.C8
open Spec.Test
variable {α β : Type} {ids : Row} {inputs : List Bits} {js : List Column}

inductive Span (ids : Row) (js : List Column) : Bits → Prop
  | unit : Span ids js (one ids)
  | left {j} : j ∈ js → Span ids js (ma ids j)
  | right {j} : j ∈ js → Span ids js (mb ids j)
  | product {j} : j ∈ js → Span ids js (mc ids j)
  | plus {x y} : Span ids js x → Span ids js y → Span ids js (Program.add x y)

theorem multiply {x} (h : Span ids js x) (a : Bool) : Span ids js (times a x) := by
  cases a
  · rw [show times false x = Program.add x x by funext i; simp [times,Program.add]]
    exact .plus h h
  · rwa [show times true x = x by funext i; simp [times]]

theorem noise_span {j : Column} (hj : j ∈ js) (p : Draw) :
    Span ids js (mask ids j p) := by
  let k := test p false false
  let u := k ^^ test p true false
  let v := k ^^ test p false true
  let w := k ^^ u ^^ v ^^ test p true true
  have e : mask ids j p = Program.add (Program.add (Program.add (times k (one ids))
      (times u (ma ids j))) (times v (mb ids j))) (times w (mc ids j)) := by
    funext i
    simp only [mask,Program.add,times,mc,ma,mb]
    cases one ids i
    · simp
    · simpa only [Bool.true_and] using polynomial p (j.a i) (j.b i)
  rw [e]
  exact .plus (.plus (.plus (multiply .unit _) (multiply (.left hj) _))
    (multiply (.right hj) _)) (multiply (.product hj) _)

theorem built_dot (a : Vec α) (xs : α → Bits) (l : List α)
    (ok : ∀ i, Built ids js inputs (xs i)) :
    Built ids js inputs (fun j => dot l a (fun i => xs i j)) := by
  induction l with
  | nil =>
    have e : (fun j => dot [] a (fun i => xs i j)) = Program.add (one ids) (one ids) := by
      funext i; simp [dot,Program.add]
    rw [e]; exact .xor .unit .unit
  | cons i l ih =>
    cases e : a i
    · simpa only [dot,e,Bool.false_and,Bool.false_xor] using ih
    · simp only [dot,e,Bool.true_and]
      exact .xor (ok i) ih

theorem built_encoded (A : Grid α) (E : Code α β) (xs : α → Bits) (b : β)
    (ok : ∀ i, Built ids js inputs (fun j => one ids j && xs i j)) :
    Built ids js inputs (fun j => one ids j && E.enc (fun i => xs i j) b) := by
  let y := fun i j => one ids j && xs i j
  have e : (fun j => one ids j && E.enc (fun i => xs i j) b) =
      fun j => dot A.pts (fun i => E.enc (unitV i) b) (fun i => y i j) := by
    funext j
    rw [← factor E A]
    unfold y
    cases one ids j
    · simp only [Bool.false_and]
      exact (congrFun E.zero b).symm
    · simp
  rw [e]; exact built_dot _ y _ ok

structure Ready (ids : Row) (inputs : List Bits) (A : Grid α) (v : α → Column) : Prop where
  left : ∀ i, Built ids (A.pts.map v) inputs (ma ids (v i))
  right : ∀ i, Built ids (A.pts.map v) inputs (mb ids (v i))

theorem span_built {A : Grid α} {v : α → Column} (h : Ready ids inputs A v)
    (B : Grid β) (E : Code α β) {x} (u : Span ids (columns B E v) x) :
    Built ids (columns B E v) inputs x := by
  have sub : A.pts.map v ⊆ columns B E v := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact List.mem_map.mpr ⟨_,B.full _,recover E v i⟩
  have a (j) (hj : j ∈ columns B E v) : Built ids (columns B E v) inputs (ma ids j) := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    exact built_encoded A E (fun i => (v i).a) k (fun i => built_mono sub (h.left i))
  have b (j) (hj : j ∈ columns B E v) : Built ids (columns B E v) inputs (mb ids j) := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    exact built_encoded A E (fun i => (v i).b) k (fun i => built_mono sub (h.right i))
  induction u with
  | unit => exact .unit
  | left e => exact a _ e
  | right e => exact b _ e
  | product e => exact .andGate e (a _ e) (b _ e)
  | plus _ _ k l => exact .xor k l
end Audit.C8
