import MCSPAudit.OPair
namespace Audit.O11
open Program Cut Packing Repair
theorem rewrite_count (g : Inst) (us : List Nat) (x y : Bits) :
    (unusedBy g.dst us).length + us.count g.dst = us.length ∧
    dist us (tick g x) (tick g y) = dist (unusedBy g.dst us) x y +
      us.count g.dst * diff (val g x) (val g y) := by
  induction us with
  | nil => simp [dist,unusedBy]
  | cons j us ih =>
    rw [dist_cons,List.count_cons,List.length_cons]
    by_cases hj : j = g.dst
    · have a : unusedBy g.dst (j::us) = unusedBy g.dst us := by simp [unusedBy,hj]
      have b (x : Bits) : tick g x j = val g x := by
        change write x g.dst (val g x) j = _
        simp [write,hj]
      rw [a,b,b,ih.2,if_pos (by simp [hj]),Nat.add_mul,Nat.one_mul]
      omega
    · have a : unusedBy g.dst (j::us) = j::unusedBy g.dst us := by simp [unusedBy,hj]
      have b (x : Bits) : tick g x j = x j := by simp [tick,write,hj]
      rw [a,b,b,ih.2,dist_cons,List.length_cons,if_neg (by simp [hj])]
      simp only [Nat.add_zero]
      omega

theorem physical (o : Wire) (p : Prog) (live : O11.live o p) (x y : Bits) :
    (usesIn o p).length + W o p = S p + excess p + 1 ∧
    Dcost p x y + diff (eval o p x) (eval o p y) =
      changedOut p x y + dist (usesIn o p) x y + GD o p x y := by
  induction p generalizing x y with
  | nil =>
    have aux : ∀ a b s : Bool, diff (a ^^ s) (b ^^ s) = diff a b := by decide
    simp [eval,Wire.read,aux,Dcost,changedOut,usesIn,dist,GD,W,S,ordinary,excess]
    cases x o.src <;> cases y o.src <;> decide
  | cons g p ih =>
    obtain ⟨len,e⟩ := ih live.2 (tick g x) (tick g y)
    obtain ⟨a,b⟩ := rewrite_count g (usesIn o p) x y
    have k : (usesIn o p).count g.dst = wt o g p + 1 := by
      change fan o g p = fan o g p - 1 + 1; have := live.1; omega
    rw [k] at a b
    rw [b,Nat.add_mul,Nat.one_mul] at e
    have f := (fees g p).2.2
    rw [usesIn,List.length_append,W,Dcost,eval,eval,changedOut,GD,
      show dist (g.args ++ unusedBy g.dst (usesIn o p)) x y =
        dist g.args x y + dist (unusedBy g.dst (usesIn o p)) x y from List.countP_append]
    omega

structure Good (Ω A : List Bits) (o : Wire) (p : Prog)
    (ids P : List Nat) (R b : Nat) : Prop where
  pos : 0 < Ω.length
  live : O11.live o p
  nd : ids.Nodup
  used : ∀ i ∈ ids, i ∈ usesIn o p
  dom : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i, x i ≠ y i → i ∈ ids
  fair : Balanced Ω ids
  sub : Ω ⊆ A
  accept : ∀ x ∈ Ω, eval o p x = true
  nearby : ShortLocal A ids P R (fun x => eval o p x = true)
  cap : A.length < 2^(b+1)


noncomputable def penalty (p : Prog) (N P R b : Nat) :=
  lossK (S p + arity p) N P R b + excess p

theorem lower {Ω A o p ids P R b} (h : Good Ω A o p ids P R b) :
    ∃ r : Row, ids.length + r.length + W o p = S p + excess p + 1 ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, dist ids x y + O11.losses p x y ≤
      dist r x y + GD o p x y + penalty p ids.length P.length R b := by
  obtain ⟨r,pr⟩ := reserve ids (usesIn o p) h.nd (fun i hi => h.used i hi)
  have len := pr.length_eq
  rw [List.length_append] at len
  refine ⟨r,by have := (O11.physical o p h.live zero zero).1; omega,?_⟩
  intro x hx y hy
  have a := pair o p x y ids P A R b _ h.nd (h.dom x hx y hy) (h.sub hx) (h.sub hy)
    (h.accept _ hx) (h.accept _ hy) h.nearby h.cap (root_bounds _).2
  have q := (O11.physical o p h.live x y).2
  have d : dist (ids ++ r) x y = dist ids x y + dist r x y := List.countP_append
  rw [h.accept x hx,h.accept y hy,show diff true true = 0 by rfl,dist_perm pr,d] at q
  unfold penalty lossK
  omega

theorem expansion (o : Wire) (p : Prog) (s : Env) :
    ∃ fs : List Signal, fs.length = W o p ∧ ∀ x y, weighted fs x y = GD o p (s x) (s y) := by
  induction p generalizing s with
  | nil => exact ⟨[],rfl,fun _ _ => rfl⟩
  | cons g p ih =>
    obtain ⟨fs,n,h⟩ := ih (fun x => tick g (s x))
    have aux (k : Nat) :
        ∃ l : List Signal, l.length = k + W o p ∧ ∀ x y,
          weighted l x y = k * diff (val g (s x)) (val g (s y)) + GD o p (tick g (s x)) (tick g (s y)) := by
      induction k with
      | zero => exact ⟨fs,by simpa using n,by simpa using h⟩
      | succ k j =>
        obtain ⟨l,b,e⟩ := j
        refine ⟨(fun x => val g (s x))::l,by simp [b,Nat.add_right_comm],?_⟩
        intro x y
        rw [wt_cons,e,Nat.succ_mul]; omega
    exact aux (wt o g p)

open Guards

noncomputable def tau (p : Prog) (N P R b : Nat) :=
  slack (S p + excess p) N (penalty p N P R b)

theorem mean {Ω A o p ids P R b} (h : Good Ω A o p ids P R b) :
    let k := penalty p ids.length P.length R b
    2*ids.length ≤ S p + excess p + 1 + 2*k ∧
    2*pairSum Ω (O11.losses p) ≤ Ω.length*(Ω.length*tau p ids.length P.length R b) := by
  obtain ⟨r,len,w⟩ := lower h
  obtain ⟨l,n,e⟩ := expansion o p id
  let fs := r.map (fun i (x : Bits) => x i) ++ l
  have size : ids.length + fs.length = S p + excess p + 1 := by simp [fs,n,← Nat.add_assoc,len]
  have eq (x y) : weighted fs x y = dist r x y + GD o p x y := by
    have a := e x y
    unfold weighted at *
    simp [fs,dist,Function.comp_def,a]
  have low := input_mean Ω ids h.fair
  have high := all_signals Ω fs
  let k := penalty p ids.length P.length R b
  have joint := pairs_on Ω (fun x y => dist ids x y + O11.losses p x y) (weighted fs) k
    (fun x hx y hy => by rw [eq]; exact w x hx y hy)
  rw [add_pairs] at joint
  have t := congrArg (fun a => Ω.length*Ω.length*a) size
  simp only [Nat.mul_add] at t
  have q : 2*pairSum Ω (O11.losses p) + Ω.length*Ω.length*(2*ids.length) ≤
      Ω.length*Ω.length*(S p+excess p+1+2*k) := by
    simp only [Nat.mul_add,Nat.mul_left_comm (Ω.length*Ω.length) 2] at *
    omega
  have a := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_left _ _) q) (Nat.mul_pos h.pos h.pos)
  refine ⟨a,?_⟩
  unfold tau slack
  rw [← Nat.mul_assoc,Nat.mul_sub]
  exact Nat.le_sub_of_add_le q

end Audit.O11
