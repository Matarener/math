import MCSPAudit.Three

namespace Audit.Repair
open Cut Program
open Guards (pairSum Uniform topDown)

theorem add_up (xs : List Bits) (N a S p b : Nat) (c m e : Bits → Nat)
    (h : ∀ x ∈ xs, 2*N+a ≤ S+2*(p+b)+3*c x+22*m x+2*e x) :
    2*(xs.length*N)+xs.length*a ≤ xs.length*S+2*(xs.length*p+xs.length*b)+
      3*total xs c+22*total xs m+2*total xs e := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

/-- The stronger Section 6 bound. All Section 5 quantities are constructed
from a program, one guess per instruction, a cut size, and a sample. -/
theorem sectionSix (Ω A : List Bits) (ids : List Nat) (o : Wire) (prog : List Op)
    (w : Guesses) (B N p b τ : Nat)
    (live : Live o prog) (pos : 0 < B) (ne : 0 < Ω.length) (hu : Uniform Ω)
    (proj : Projections Ω (prepared o prog (advice w) B) B)
    (hl : 2*pairSum Ω (L prog) ≤ Ω.length*(Ω.length*τ))
    (sub : Ω ⊆ A) (correct : Local A ids (fun x => run o prog x = true))
    (cap : A.length ≤ 2^b) (nd : ids.Nodup) (size : N ≤ ids.length + p)
    (accept : ∀ x ∈ Ω, run o prog x = true) :
    7*(Ω.length*ands prog) + 16*(Ω.length*N) ≤
      8*(Ω.length*prog.length + 2*(Ω.length*p + Ω.length*b) + 3*Ω.length +
          25*(Ω.length*H o prog w B) + 44*(Ω.length*τ) + 238*total Ω (U o prog w)) := by
  obtain ⟨marks0,cmp,hits0⟩ := three hu ne o prog w live pos proj τ hl
  have mk := sum_bound Ω (M o prog w B) (U o prog w) (H o prog w B + J o prog w B)
    2 (fun x _ => marks0 x)
  have tails := tail_bound Ω o prog (advice w) pos hu (realizes_of_width _ _ _ proj)
  have joint := add_up Ω N (ands prog) prog.length p b (C o prog w B) (M o prog w B)
    (fun x => Forest.extra (reduced o prog (advice w) B x) topDown x) (by
      intro x hx
      have a := anchored o prog (advice w) pos A ids b correct cap nd x (sub hx) (accept x hx) topDown
      simp only [C,M]
      omega)
  rw [Nat.mul_add,Nat.mul_one] at cmp
  rw [Nat.mul_add] at mk
  omega

theorem reduction (Ω A : List Bits) (ids : List Nat) (o : Wire) (prog : List Op)
    (w : Guesses) (B N p b τ : Nat)
    (live : Live o prog) (pos : 0 < B) (ne : 0 < Ω.length) (hu : Uniform Ω)
    (proj : Projections Ω (prepared o prog (advice w) B) B)
    (hl : 2*pairSum Ω (L prog) ≤ Ω.length*(Ω.length*τ))
    (sub : Ω ⊆ A) (correct : Local A ids (fun x => run o prog x = true))
    (cap : A.length ≤ 2^b) (nd : ids.Nodup) (size : N ≤ ids.length + p)
    (accept : ∀ x ∈ Ω, run o prog x = true)
    (short : Bits → Prop) (d : Bits) (G : Nat)
    (witness : ∀ v, short v → ∃ x, run o prog (add x v) ≠ run o prog x)
    (xorLemma : (∀ v, short v → ¬ Kernel o prog v) →
      8*(Ω.length*N) + G ≤ 4*(Ω.length*xors prog) + 9*(Ω.length*(ports o prog d).length)) :
    280*(Ω.length*N) + 7*G ≤ 140*(Ω.length*prog.length) +
      112*(2*(Ω.length*p + Ω.length*b) + 3*Ω.length + 25*(Ω.length*H o prog w B) +
      44*(Ω.length*τ) + 238*total Ω (U o prog w)) + 63*Ω.length := by
  have bound := sectionSix Ω A ids o prog w B N p b τ live pos ne hu proj hl
    sub correct cap nd size accept
  have lin := xorLemma (distance o prog short witness)
  obtain ⟨hk,hs⟩ := costs o prog d
  apply XorBound.combine _ _ (Ω.length*ands prog) (Ω.length*xors prog)
    (Ω.length*(ports o prog d).length) _ _ _ _ lin
  · rw [← Nat.mul_add, hs]; exact Nat.le_refl _
  · rw [hk,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm Ω.length 2]; exact Nat.le_refl _
  · omega
end Audit.Repair
