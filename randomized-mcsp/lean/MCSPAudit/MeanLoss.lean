import MCSPAudit.WireIdentity
namespace Audit.Packing
open Program Repair Guards

def Balanced (Ω : List Bits) (ids : List Nat) :=
  ∀ i ∈ ids, 2 * Ω.countP (fun x => x i) = Ω.length

theorem balanced_of_rich (Ω : List Bits) (ids : List Nat) (hu : Uniform Ω)
    (rich : ∀ i ∈ ids, ∃ x ∈ Ω, ∃ y ∈ Ω, x i ≠ y i) : Balanced Ω ids := by
  intro i hi
  obtain ⟨x,hx,y,hy,e⟩ := rich i hi
  have h : Independent Ω [.var i] :=
    ⟨⟨x,hx,y,hy,by simp,by simpa [Side.eval,Side.row,Side.bias,parity] using e⟩,trivial⟩
  have a : pass [.var i] = fun z => z i := by
    funext z; simp [pass,Side.eval,Side.row,Side.bias,parity]
  have b := exact_mass hu h
  rw [a] at b
  exact b

theorem two_counts (Ω : List Bits) (f : Signal) :
    Ω.countP f + Ω.countP (fun x => !f x) = Ω.length := by
  have := (List.filter_append_perm f Ω).length_eq
  simpa only [List.length_append,List.countP_eq_length_filter] using this

theorem one_signal (Ω : List Bits) (f : Signal) :
    2*pairSum Ω (fun x y => diff (f x) (f y)) ≤ Ω.length*Ω.length ∧
    (2*Ω.countP f = Ω.length →
      2*pairSum Ω (fun x y => diff (f x) (f y)) = Ω.length*Ω.length) := by
  have split0 : (fun x y => diff (f x) (f y)) =
      fun x y => (f x).toNat * (!f y).toNat + (!f x).toNat * (f y).toNat := by
    funext x y; cases f x <;> cases f y <;> decide
  rw [split0,add_pairs,product Ω f (fun x => !f x),product Ω (fun x => !f x) f]
  have q := two_counts Ω f
  have aux (a b n : Nat) (e : a+b = n) :
      2*(a*b+b*a) ≤ n*n ∧ (2*a = n → 2*(a*b+b*a) = n*n) := by
    subst n
    have := square a b
    constructor
    · grind
    · intro h
      have : a = b := by omega
      subst b; grind
  exact aux _ _ _ q

theorem all_signals (Ω : List Bits) (fs : List Signal) :
    2*pairSum Ω (weighted fs) ≤ Ω.length*Ω.length*fs.length := by
  induction fs with
  | nil =>
    have e : weighted [] = fun _ _ => 0 := rfl
    simp [e,pairSum,zero_total]
  | cons f fs ih =>
    have e : weighted (f::fs) = fun x y => diff (f x) (f y) + weighted fs x y := by
      funext x y; exact wt_cons ..
    have := (one_signal Ω f).1
    rw [e,add_pairs,List.length_cons,Nat.mul_succ]; omega

theorem input_mean (Ω : List Bits) (ids : List Nat) (h : Balanced Ω ids) :
    2*pairSum Ω (dist ids) = Ω.length*Ω.length*ids.length := by
  induction ids with
  | nil =>
    have e : dist [] = fun _ _ => 0 := rfl
    simp [e,pairSum,zero_total]
  | cons i ids ih =>
    have e : dist (i::ids) = fun x y => diff (x i) (y i) + dist ids x y := by
      funext x y; exact dist_cons ..
    have a := (one_signal Ω (fun x => x i)).2 (h _ List.mem_cons_self)
    have b := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [e,add_pairs,List.length_cons,Nat.mul_succ]; omega

theorem total_on (Ω : List Bits) (f g : Bits → Nat) (k : Nat)
    (h : ∀ x ∈ Ω, f x ≤ g x + k) : total Ω f ≤ total Ω g + Ω.length*k := by
  induction Ω with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

theorem pairs_on (Ω : List Bits) (f g : Bits → Bits → Nat) (k : Nat)
    (h : ∀ x ∈ Ω, ∀ y ∈ Ω, f x y ≤ g x y + k) :
    pairSum Ω f ≤ pairSum Ω g + Ω.length*Ω.length*k := by
  rw [Nat.mul_assoc]
  exact total_on Ω _ _ _ (fun x hx => total_on Ω _ _ k (h x hx))

/-- The local radius and the patch are the Section 2 data. Each coordinate
varies only within the given finite input domain. The program uses every
listed input, and every instruction is live. -/
structure Sample (Ω A : List Bits) (o : Wire) (p : List Op)
    (ids P : List Nat) (R b : Nat) : Prop where
  pos : 0 < Ω.length
  live : Live o p
  nd : ids.Nodup
  used : ∀ i ∈ ids, 0 < consumers o i p
  dom : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i, x i ≠ y i → i ∈ ids
  fair : Balanced Ω ids
  sub : Ω ⊆ A
  accept : ∀ x ∈ Ω, run o p x = true
  nearby : ShortLocal A ids P R (fun x => run o p x = true)
  cap : A.length < 2^(b+1)

variable {Ω A : List Bits} {o : Wire} {p : List Op} {ids P : List Nat} {R b : Nat}

theorem pointwise (h : Sample Ω A o p ids P R b) (s : Nat)
    (sq : 2*p.length*b < (s+1)*(s+1)) :
    ∃ fs : List Signal, ids.length + fs.length = p.length+1 ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        dist ids x y + L p x y ≤ weighted fs x y + K ids.length P.length R b s := by
  obtain ⟨fs,len,w⟩ := wires o p h.live ids h.nd h.used
  refine ⟨fs,len,?_⟩
  intro x hx y hy
  have a := pair_bound o p x y ids P A R b s h.nd (h.dom x hx y hy) (h.sub hx) (h.sub hy)
    (h.accept _ hx) (h.accept _ hy) h.nearby h.cap sq
  have q := w x y
  rw [h.accept x hx,h.accept y hy,show diff true true = 0 by rfl] at q
  omega

theorem mean_raw (h : Sample Ω A o p ids P R b) (s : Nat)
    (sq : 2*p.length*b < (s+1)*(s+1)) :
    2*pairSum Ω (L p) + Ω.length*Ω.length*(2*ids.length) ≤
      Ω.length*Ω.length*(p.length + 1 + 2*K ids.length P.length R b s) := by
  obtain ⟨fs,len,w⟩ := pointwise h s sq
  have low := input_mean Ω ids h.fair
  have high := all_signals Ω fs
  have joint := pairs_on Ω (fun x y => dist ids x y + L p x y) (weighted fs) _ w
  rw [add_pairs] at joint
  have e := congrArg (fun n => Ω.length*Ω.length*n) len
  simp only [Nat.mul_add,Nat.mul_left_comm (Ω.length*Ω.length) 2] at e ⊢
  omega

def slack (S N k : Nat) := S + 1 + 2*k - 2*N

theorem mean_loss (h : Sample Ω A o p ids P R b) (s : Nat)
    (sq : 2*p.length*b < (s+1)*(s+1)) :
    let k := K ids.length P.length R b s
    2*ids.length ≤ p.length + 1 + 2*k ∧
    2*pairSum Ω (L p) ≤ Ω.length*(Ω.length*slack p.length ids.length k) := by
  have q := mean_raw h s sq
  have n := Nat.mul_pos h.pos h.pos
  have low := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_left _ _) q) n
  refine ⟨low,?_⟩
  dsimp only [slack]
  rw [← Nat.mul_assoc,Nat.mul_sub]
  omega
end Audit.Packing
