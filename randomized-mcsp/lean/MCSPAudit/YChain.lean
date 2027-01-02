import MCSPAudit.YCorollary
namespace Audit.Anchor
open Program Cut Packing Repair O11 IR X7 Comp Classical
noncomputable section

def joinAt (k : Nat) : Op := ⟨k+1,⟨k,false⟩,⟨k+1,false⟩,true,false⟩
def chain (k : Nat) : Nat → Prog
  | 0 => []
  | n+1 => .bin (joinAt k) :: chain (k+1) n
def noneTap : Tap := fun _ => []

theorem chain_counts (k n : Nat) :
    S (chain k n) = n ∧ O11.A (chain k n) = n ∧ width noneTap (chain k n) = 0 := by
  induction n generalizing k with
  | zero => simp [chain,S,O11.A,ordinary,ands,width]
  | succ n ih =>
    have h := ih (k+1)
    simp [chain,S,O11.A,ordinary,ands,joinAt,width] at h ⊢
    omega

theorem chain_truth (k n : Nat) (x : Bits) :
    eval ⟨k+n,false⟩ (chain k n) x = true ↔ ∀ i, k ≤ i → i ≤ k+n → x i = true := by
  induction n generalizing k x with
  | zero =>
    simp only [chain,eval,Wire.read,Nat.add_zero,Bool.xor_false]
    exact ⟨fun h i a b => (Nat.le_antisymm b a).symm ▸ h,fun h => h _ (by omega) (by omega)⟩
  | succ n ih =>
    rw [chain,eval,show k + (n+1) = k+1+n by omega,ih]
    have e (i : Nat) : tick (.bin (joinAt k)) x i =
        if i = k+1 then x k && x (k+1) else x i := by simp [tick,write,Inst.dst,O11.val,joinAt,out,applyGate,logic]
    constructor
    · intro h i a b
      have w := h (k+1) (by omega) (by omega)
      rw [e,if_pos rfl,Bool.and_eq_true] at w
      by_cases u : i = k
      · exact u.symm ▸ w.1
      by_cases v : i = k+1
      · exact v.symm ▸ w.2
      have y := h i (by omega) b
      rwa [e,if_neg v] at y
    · intro h i a b
      rw [e]
      split
      · rw [Bool.and_eq_true]; exact ⟨h _ (by omega) (by omega),h _ (by omega) (by omega)⟩
      · exact h i (by omega) b

theorem fresh {k : Nat} {rows : Forms}
    (old : ∀ f ∈ rows, ∃ i < k, f = raw i) : OpenPair rows (raw k) (raw (k+1)) := by
  have ok (j : Nat) (h : k ≤ j) : Silent rows (unitMask j) := by
    intro f hf
    obtain ⟨i,l,rfl⟩ := old f hf
    simp [raw,unitMask,show j ≠ i by omega]
  constructor
  · intro v; have := v _ (ok k (by omega)); simp [raw,unitMask] at this
  constructor
  · intro v; have := v _ (ok (k+1) (by omega)); simp [raw,unitMask] at this
  · intro v; have := v _ (ok k (by omega)); simp [raw,unitMask] at this

theorem through (k n : Nat) (z : State) (x : Bits)
    (pos : ∀ i, k ≤ i → i ≤ k+n → x i = true)
    (old : ∀ f ∈ z.rows, ∃ i < k, f = raw i)
    (regs : ∀ i, k ≤ i → i ≤ k+n → z.f i = raw i) :
    (walk noneTap (chain k n) x z).B = z.B+n := by
  induction n generalizing k z x with
  | zero => rfl
  | succ n ih =>
    let y := tick (.bin (joinAt k)) x
    let u := move noneTap (chain (k+1) n) x z (.bin (joinAt k))
    have op := fresh old
    have a := regs k (by omega) (by omega)
    have b := regs (k+1) (by omega) (by omega)
    have l := pos k (by omega) (by omega)
    have r := pos (k+1) (by omega) (by omega)
    have row : u.rows = z.rows ++ [raw k] := by simp [u,move,joinAt,a,b,test,op]
    have num : u.B = z.B+1 := by simp [u,move,joinAt,a,b,test,op]
    have arg (i) (lo : k+1 ≤ i) (hi : i ≤ k+1+n) : u.f i = raw i := by
      by_cases e : i = k+1
      · subst i
        simp [u,move,put,joinAt,a,b,Wire.read,l,result,op.1,op.2.1,op.2.2,mux]
      · simp [u,move,put,joinAt,e,regs i (by omega) (by omega)]
    have good (i) (lo : k+1 ≤ i) (hi : i ≤ k+1+n) : y i = true := by
      simp [y,tick,write,Inst.dst,O11.val,joinAt,out,applyGate,logic,l,r,pos i (by omega) (by omega)]
    have pre (f) (h : f ∈ u.rows) : ∃ i < k+1, f = raw i := by
      rw [row] at h
      rcases List.mem_append.mp h with q|q
      · obtain ⟨i,lt,eq⟩ := old f q
        exact ⟨i,by omega,eq⟩
      · exact ⟨k,by omega,List.mem_singleton.mp q⟩
    change (walk noneTap (chain (k+1) n) y u).B = _
    rw [ih _ _ _ good pre arg,num]
    omega

theorem all_survive (n : Nat) :
    let ids := List.range (n+1)
    let x : Bits := fun i => decide (i ≤ n)
    (stats ids [] noneTap (chain 0 n) x).B = n := by
  dsimp only [stats]
  refine (through 0 n (start (List.range (n+1)) []) (fun i => decide (i ≤ n)) ?_ ?_ ?_).trans (Nat.zero_add n)
  · simp
  · simp [start]
  · intro i _ hi
    simp [start,show i < n+1 by omega]

end
end Audit.Anchor
