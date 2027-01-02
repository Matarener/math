import MCSPAudit.ZPorts
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical

open X7 (blank)
def Masked (k d : Bits) := ∀ i, k i = true → d i = false
def Marked (k : Bits) (s : Nat → Signal) := ∀ i, k i = true → s i = blank

theorem next_mark {k s} (a : Marked k s) (g : Inst) (c : Signal)
    (e : updateK k g g.dst = true → c = blank) :
    Marked (updateK k g) (fun i => if i = g.dst then c else s i) := by
  intro i hi
  dsimp only
  split
  next eq => exact e (eq ▸ hi)
  next ne =>
    apply a
    cases g <;> simp [Inst.dst] at ne <;> simpa [updateK,write,ne] using hi

theorem zeros {k d : Bits} (e : Masked k d) (l : Row)
    (z : ∀ b ∈ (retain k l).map d, b = false) : ∀ b ∈ l.map d, b = false := by
  intro b hb
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
  by_cases h : k i = true
  · exact e i h
  · exact z _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hi,by simp [h]⟩))

theorem recover_scan (t : Tap) (o : Wire) (p : Prog) {k d : Bits} (e : Masked k d)
    (z : ∀ b ∈ compact t o p k d, b = false) : ∀ b ∈ scan t o p d, b = false := by
  induction p generalizing k d with
  | nil => exact zeros e [o.src] z
  | cons g p ih =>
    have h : Masked (updateK k g) (dif g d) := by
      intro i hi
      by_cases v : i = g.dst
      · cases g <;> simp [updateK,dif,Inst.dst,write,v] at hi ⊢
      · cases g <;> simp [Inst.dst] at v <;>
          simp [updateK,dif,lin,write,v] at hi ⊢ <;> exact e _ hi
    have first := zeros e (outs t g p) (fun b hb => z b (List.mem_append_left _ hb))
    have tail := ih h (fun b hb => z b (List.mem_append_right _ hb))
    have eq : scan t o (g::p) d = (outs t g p).map d ++ scan t o p (dif g d) := by
      cases g with
      | ask => rfl
      | bin g => cases u : g.isAnd <;> simp [scan,dif,outs,u]
    rw [eq]
    exact fun b hb => (List.mem_append.mp hb).elim (first b) (tail b)

end Audit.Comp
