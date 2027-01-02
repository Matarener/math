import MCSPAudit.ZPromote
import MCSPAudit.ZFiber
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical

theorem count_le {U p s h k l} (full : Bool) (st : Stored s k h) (sub : h ⊆ l) :
    countNew U (promote full p k) s l ≤ countNew U p s h := by
  induction p generalizing s h l k with
  | nil => exact Nat.le_refl _
  | cons g p ih =>
    cases g with
    | bin g =>
      have a : Stored (advance s (.bin g)) (updateK k (.bin g)) h := stored_next st _
      rw [promote,countNew]
      split
      next e =>
        have d : both k g = true := (Bool.and_eq_true _ _ |>.mp e).2
        obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp d
        have zero : ¬ Amb U l (signal s (.ask (oracleOf g))) := by
          rintro ⟨x,y,_,_,eq,ne⟩
          apply ne
          exact same_val (.bin g) (s x) (s y) (by
            intro i hi
            rcases List.mem_cons.mp hi with rfl|hi
            · exact eq _ (sub (st _ u))
            · have r : i = g.right.src := List.mem_singleton.mp hi
              subst i; exact eq _ (sub (st _ v)))
        rw [countNew,if_neg zero,Nat.add_zero]
        exact ih a (fun _ hx => List.mem_cons_of_mem _ (sub hx))
      · exact ih a sub
    | ask q =>
      have a := stored_next st (.ask q)
      let f := signal s (.ask q)
      have e : Amb U l f → Amb U h f := by
        rintro ⟨x,y,hx,hy,j,ne⟩
        exact ⟨x,y,hx,hy,fun i hi => j i (sub hi),ne⟩
      rw [promote,countNew,countNew]
      apply Nat.add_le_add (ih a (List.cons_subset.mpr
        ⟨List.mem_cons_self,fun _ b => List.mem_cons_of_mem f (sub b)⟩))
      split
      next m => rw [if_pos (e m)]; exact Nat.le_refl _
      · exact Nat.zero_le _

/-- Same output wire, unrestricted number of oracle calls, bounded width
and no greater number of informative calls on the fixed domain. -/
def Minimal (U : Domain) (D : Nat) (o : Wire) (p : Prog) :=
  WidthOK D p ∧ ∀ z : Prog, WidthOK D z →
    countNew U z id [] ≤ countNew U p id [] →
    (∀ x, eval o z x = eval o p x) → S p ≤ S z

theorem no_double {U D o p} (d : 2 ≤ D) (m : Minimal U D o p) : twice p zero = 0 := by
  have u := m.2 (promote true p zero) (promote_width d m.1 true zero)
    (count_le true (show Stored id zero [] by simp [Stored,zero]) (fun _ e => e))
    (fun x => (promotion true o p zero x).1)
  have v := (promotion true o p zero zero).2
  have e : move true = both := by funext k g; simp [move]
  rw [e] at v
  unfold twice; omega

theorem minimal_fiber {U D o p t} (d : 2 ≤ D) (m : Minimal U D o p)
    (_tr : Tracks U t p id []) (x : Bits) (w : Guesses) :
    fixedLeaves t o w p 0 0 id + costF (frozen t p zero x) =
      S p + freePorts t o p zero ∧
    fixedLeaves t o w p 0 0 id + costF (frozen t p zero x) ≤ S p + IR.width t p + 1 := by
  rw [billed]
  have a := no_double d m
  have b := balance t o p zero
  have z := size t p zero x
  omega

end Audit.Comp
