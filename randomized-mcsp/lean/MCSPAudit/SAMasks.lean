import MCSPAudit.WSRamification
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

def volume (N r : Nat) := (r+1)*N^r

theorem unique_list {α : Type} (l : List α) (p : α → Prop) (h : ∀ x, p x → x ∈ l) :
    ∃ s : List α, s.Nodup ∧ ∀ x, x ∈ s ↔ p x := by
  induction l generalizing p with
  | nil => exact ⟨[],by simp,fun x => ⟨by simp,h x⟩⟩
  | cons x l ih =>
    obtain ⟨s,d,e⟩ := ih (fun t => p t ∧ t ≠ x)
      (fun t ht => (List.mem_cons.mp (h t ht.1)).resolve_left ht.2)
    by_cases u : p x
    · exact ⟨x::s,List.nodup_cons.mpr ⟨by simp [e],d⟩,fun t => by
        rw [List.mem_cons,e]; by_cases b : t = x <;> simp_all⟩
    · exact ⟨s,d,fun t => by rw [e]; exact ⟨And.left,fun w => ⟨w,by rintro rfl; contradiction⟩⟩⟩

theorem enumeration (nd : ids.Nodup) : ∃ Ω : List Bits, Ω.Nodup ∧
    ∀ v : Bits, v ∈ Ω ↔ supported ids v := by
  let M := ball ids ids.length
  have all : ∀ v, supported ids v → v ∈ M := fun _ h =>
    covers nd h List.countP_le_length
  exact unique_list M _ all

end Audit.Sampling
