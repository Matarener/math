import MCSPAudit.RRParts
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}

variable (A : Pointed β R)

/-- Eliminate the leading coefficient when it is attainable.
Otherwise retain it as a gap coordinate. -/
theorem split_top (n : Nat) (c : Symbol) :
    ∃ f d, InL A (n+1) f ∧ (occurs A (n+1) → d = nilV) ∧
      A.cf f (n+1) = add c d := by
  by_cases h : occurs A (n+1)
  · obtain ⟨u,p,q⟩ := monic A h
    exact ⟨_,nilV,scalar A c p,fun _ => rfl,by rw [A.cf_scale,q,mul_one,field.zero]⟩
  · exact ⟨A.con nilV,c,by unfold InL; rw [A.c0]; omega,fun oc => (h oc).elim,
      by rw [A.above _ _ (by rw [A.c0]; omega),field.char_two]⟩

theorem normalize {n : Nat} (x : Part) (hx : bounded n x) :
    ∃ y, normal A n y ∧ equivalent A x y := by
  induction n generalizing x with
  | zero =>
    refine ⟨x,⟨hx,fun i _ => hx i (by omega)⟩,A.con nilV,?_⟩
    intro i; rw [A.above _ _ (by rw [A.c0]; omega),field.char_two]
  | succ n ih =>
    obtain ⟨f,d,hf,z,e⟩ := split_top A n (x n)
    let r := put n (fun i => add (x i) (A.cf f (i+1))) nilV
    have br : bounded n r := by
      intro i hi
      by_cases k : i = n
      · simp [r,put,k]
      · have u : A.pole f ≤ n+1 := hf
        simp [r,put,k,hx i (by omega),A.above f (i+1) (by omega),field.zero]
    obtain ⟨y,u,g,v⟩ := ih r br
    refine ⟨put n y d,⟨?_,?_⟩,A.plus f g,?_⟩
    · intro i hi; simp [put,show i ≠ n by omega,u.1 i (by omega)]
    · intro i hi
      by_cases k : i = n
      · subst i; simp [put,z hi]
      · simp [put,k,u.2 i hi]
    · intro i
      rw [A.cf_add,v]
      by_cases k : i = n
      · subst i; simp [r,put,e,u.1 n (Nat.le_refl _),field.zero]
      · simp only [r,put,if_neg k]
        funext j
        exact (show ∀ a b c : Bool, (a ^^ ((b ^^ a) ^^ c)) = (b ^^ c) by decide) _ _ _

/-- At most q^g classes of principal parts modulo global functions
regular off Q. The label need not respect addition. -/
def ObstructionBound (g : Nat) :=
  ∃ label : Part → Fin (512^g), ∀ n x y, bounded n x → bounded n y →
    label x = label y → equivalent A x y

theorem gap_bound {g} (h : ObstructionBound A g) (n : Nat) : gaps A n ≤ g := by
  obtain ⟨lab,k⟩ := h
  obtain ⟨l,nd,sub,len⟩ := normals A n
  have d := map_on nd lab (fun x hx y hy e =>
    unique A (sub x hx) (sub y hy) (k n _ _ (sub x hx).1 (sub y hy).1 e))
  have s := fits d (show l.map lab ⊆ (finGrid (512^g)).pts from
    fun i _ => (finGrid _).full i)
  rw [List.length_map,len,show (finGrid (512^g)).pts.length = 512^g from List.length_finRange] at s
  exact Nat.le_of_not_gt (fun e => Nat.not_lt_of_ge s (Nat.pow_lt_pow_right (by decide) e))

end Audit.C8.RR
