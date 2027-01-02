import MCSPAudit.OAbove
namespace Audit.O11
open Program Cut Packing Repair

open X7 (Short single_short Checks)
open Classical

def clean (o : Wire) : Prog → Prog
  | [] => []
  | g::p => if 0 < fan o g (clean o p) then g :: clean o p else clean o p

theorem depends (o : Wire) (p : Prog) (x y : Bits)
    (e : ∀ i ∈ usesIn o p, x i = y i) : eval o p x = eval o p y := by
  induction p generalizing x y with
  | nil => simp [eval,Wire.read,e o.src (by simp [usesIn])]
  | cons g p ih =>
    rw [eval,eval]
    apply ih
    intro i hi
    by_cases he : i = g.dst
    · have v := same_val g x y (fun j hj => e j (by simp [usesIn,hj]))
      simp [tick,write,he,v]
    · have d := e i (by simp [usesIn,unusedBy,hi,he])
      simp [tick,write,he,d]

theorem clean_spec (o : Wire) (p : Prog) :
    live o (clean o p) ∧ S (clean o p) ≤ S p ∧ arity (clean o p) ≤ arity p ∧
      (∀ x, eval o (clean o p) x = eval o p x) := by
  induction p with
  | nil => simp [clean,live]
  | cons g p ih =>
    obtain ⟨l,s,a,e⟩ := ih
    rw [clean]
    split
    next h =>
      refine ⟨⟨h,l⟩,?_,?_,fun x => e (tick g x)⟩
      · cases g <;> simp [S,ordinary] at s ⊢ <;> omega
      · cases g <;> simp [arity,a]
    next h =>
      refine ⟨l,?_,?_,?_⟩
      · cases g <;> simp [S,ordinary] at s ⊢ <;> omega
      · cases g <;> simp [arity] <;> omega
      intro x
      rw [eval,← e]
      apply depends
      intro i hi
      have ne : i ≠ g.dst := fun eq => h (List.count_pos_iff.mpr (eq ▸ hi))
      simp [tick,write,ne]

end Audit.O11
