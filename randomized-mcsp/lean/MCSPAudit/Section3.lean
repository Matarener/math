import MCSPAudit.Exact
namespace Audit.Packing
open Cut Program Repair Guards

theorem existsRoot (n : Nat) : ∃ s, s*s ≤ n ∧ n < (s+1)*(s+1) := by
  have u : ∃ s, n < (s+1)*(s+1) := by
    refine ⟨n,?_⟩
    rw [Nat.mul_succ]; omega
  obtain ⟨s,hi,least⟩ := Guards.minimum u
  refine ⟨s,?_,hi⟩
  cases s with
  | zero => simp
  | succ t =>
    exact Nat.le_of_not_lt (fun e => Nat.not_succ_le_self _ (least t e))

noncomputable def root (n : Nat) := Classical.choose (existsRoot n)

theorem root_bounds (n : Nat) : root n * root n ≤ n ∧ n < (root n + 1)*(root n + 1) :=
  Classical.choose_spec (existsRoot n)

noncomputable def lossK (S N p R b : Nat) := K N p R b (root (2*S*b))

variable {Ω A : List Bits} {o : Wire} {prog : List Op} {ids P : List Nat} {R b : Nat}

theorem expectation (h : Sample Ω A o prog ids P R b) :
    let k := lossK prog.length ids.length P.length R b
    2*ids.length ≤ prog.length+1+2*k ∧
    2*pairSum Ω (L prog) ≤ Ω.length*(Ω.length*slack prog.length ids.length k) :=
  mean_loss h _ (root_bounds _).2

theorem paper_budget (h : Sample Ω A o prog ids P R b) (small : prog.length ≤ 3*ids.length) :
    let k := K ids.length P.length R b (root (6*ids.length*b))
    2*ids.length ≤ prog.length+1+2*k ∧
    2*pairSum Ω (L prog) ≤ Ω.length*(Ω.length*slack prog.length ids.length k) :=
  mean_loss h _ (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) (root_bounds _).2)

def free (ids P : List Nat) := ids.filter (fun i => decide (i ∉ P))

theorem outside (i : Nat) (hi : i ∈ free ids P) (k : Nat) (hk : k ∈ P ∨ k ∉ ids) : i ≠ k := by
  simp [free] at hi
  grind

theorem short_local {f : Bits → Prop} (h : ShortLocal A ids P R f)
    (nd : ids.Nodup) (r : 2 ≤ R) : Local A (free ids P) f := by
  have one (x : Bits) (i : Nat) : dist ids x (Col.flip x i) ≤ 1 := by
    refine Nat.le_trans (counting ids _ _ ?_) (occ ids nd i)
    intro j _ hj
    by_cases e : i = j
    · simp [e]
    · simp [Col.flip,e] at hj
  have fix (x : Bits) (i : Nat) (hi : i ∈ free ids P) (k : Nat) (hk : k ∈ P ∨ k ∉ ids) :
      x k = Col.flip x i k := by
    have e : i ≠ k := outside i hi k hk
    have he : (i == k) = false := beq_eq_false_iff_ne.mpr e
    simp only [Col.flip,he,Bool.xor_false]
  constructor
  · intro x hx i hi ok
    exact h.step x hx _ (Nat.le_trans (one x i) (by omega))
      (fun k hk => fix x i hi k (.inl hk)) (fun k hk => fix x i hi k (.inr hk)) ok
  · intro x hx i hi j hj ok
    let y := Col.flip x i
    let z := Col.flip y j
    have lim : dist ids x z ≤ R := by
      have a := count_or ids (fun k => x k ^^ y k) (fun k => y k ^^ z k)
      refine Nat.le_trans (counting ids _ _ ?_) (Nat.le_trans a
        (Nat.le_trans (Nat.add_le_add (one x i) (one y j)) r))
      intro k _ e
      have aux : ∀ a b c : Bool, (a ^^ c) = true → ((a ^^ b) || (b ^^ c)) = true := by decide
      exact aux _ _ _ e
    have fixed (k : Nat) (hk : k ∈ P ∨ k ∉ ids) := (fix x i hi k hk).trans (fix y j hj k hk)
    exact h.step x hx _ lim (fun k hk => fixed k (.inl hk)) (fun k hk => fixed k (.inr hk)) ok

/-- Section 6 uses an upper bound on the dictionary size, rounded up. -/
def columnBits (n b : Nat) := if n ≤ 2^b then b else b+1

theorem combined (h : Sample Ω A o prog ids P R b) (r : 2 ≤ R) (w : Guesses) (B : Nat)
    (pos : 0 < B) (hu : Uniform Ω)
    (proj : Projections Ω (prepared o prog (advice w) B) B) :
    let k := lossK prog.length ids.length P.length R b
    let τ := slack prog.length ids.length k
    7*(Ω.length*ands prog) + 16*(Ω.length*ids.length) ≤
      8*(Ω.length*prog.length + 2*(Ω.length*P.length + Ω.length*columnBits A.length b) + 3*Ω.length +
          25*(Ω.length*H o prog w B) + 44*(Ω.length*τ) + 238*total Ω (U o prog w)) := by
  have size : ids.length ≤ (free ids P).length + P.length := by
    rw [← List.length_append]
    apply Col.incl h.nd
    intro i hi
    by_cases e : i ∈ P <;> simp [free,hi,e]
  have cap : A.length ≤ 2^columnBits A.length b := by
    unfold columnBits
    split
    · assumption
    · exact Nat.le_of_lt h.cap
  exact Repair.sectionSix Ω A (free ids P) o prog w B ids.length P.length _ _ h.live pos h.pos hu proj
    (expectation h).2 h.sub (short_local h.nearby h.nd r) cap (h.nd.filter _) size h.accept

end Audit.Packing
