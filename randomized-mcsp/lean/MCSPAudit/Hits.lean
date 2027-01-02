import MCSPAudit.Bounds
/-! Counting the ordered pairs in the first-mark estimate, Section 5. -/
namespace Audit.Guards
abbrev Pair := Side × Side

def corner (z : Pair) (x : Bits) := (!z.1.eval x && !z.2.eval x)
def edge (z : Pair) (x : Bits) := z.1.eval x ^^ z.2.eval x
def loss (z : Pair) (x y : Bits) :=
  ((z.1.eval x ^^ z.1.eval y) ^^ (z.2.eval x ^^ z.2.eval y)) &&
  ((z.1.eval x && z.2.eval x) == (z.1.eval y && z.2.eval y))

theorem truth (z : Pair) (x y : Bits) :
    (loss z x y).toNat =
      (corner z x).toNat * (edge z y).toNat + (edge z x).toNat * (corner z y).toNat := by
  unfold loss corner edge
  cases z.1.eval x <;> cases z.2.eval x <;> cases z.1.eval y <;> cases z.2.eval y <;> decide

theorem neg_side (s : Side) (x : Bits) : (Side.neg s).eval x = !s.eval x := by
  simp [Side.eval, Side.row, Side.bias]

def signed (s : Side) (a : Bool) := if a then s else Side.neg s

theorem signed_eval (s : Side) (a : Bool) (x : Bits) :
    (signed s a).eval x = (s.eval x == a) := by
  cases a <;> simp [signed, neg_side]

theorem quarter {Ω : List Bits} (hu : Uniform Ω) {z : Pair} (hi : Independent Ω [z.1,z.2])
    (a b : Bool) :
    4 * Ω.countP (fun x => (z.1.eval x == a) && (z.2.eval x == b)) = Ω.length := by
  obtain ⟨⟨x,hx,y,hy,eq,ne⟩,⟨v,hv,w,hw,_,nw⟩,_⟩ := hi
  have h : Independent Ω [signed z.1 a,signed z.2 b] := by
    refine ⟨⟨x,hx,y,hy,?_,?_⟩,⟨v,hv,w,hw,by simp,?_⟩,trivial⟩
    · simp [signed_eval,eq z.2 (by simp)]
    · cases a <;> simp [signed_eval, ne]
    · cases b <;> simp [signed_eval, nw]
  have eqv : pass [signed z.1 a,signed z.2 b] =
      (fun x => (z.1.eval x == a) && (z.2.eval x == b)) := by
    funext x
    simp [pass,signed_eval]
  simpa only [eqv] using exact_mass hu h

theorem mass {Ω : List Bits} (hu : Uniform Ω) {z : Pair} (hi : Independent Ω [z.1,z.2]) :
    4*Ω.countP (corner z) = Ω.length ∧ 2*Ω.countP (edge z) = Ω.length := by
  have h0 := quarter hu hi false false
  have h1 := quarter hu hi false true
  have h2 := quarter hu hi true false
  constructor
  · simpa [corner] using h0
  · have both (xs : List Bits) :
        xs.countP (edge z) =
        xs.countP (fun x => (z.1.eval x == false) && (z.2.eval x == true)) +
        xs.countP (fun x => (z.1.eval x == true) && (z.2.eval x == false)) := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [List.countP_cons,List.countP_cons,List.countP_cons,ih]
        cases e : z.1.eval x <;> cases d : z.2.eval x <;> simp [edge,e,d] <;> omega
    have := both Ω
    omega

def pairSum (Ω : List Bits) (f : Bits → Bits → Nat) :=
  total Ω (fun x => total Ω (f x))

theorem add_total (Ω : List Bits) (a b : Bits → Nat) :
    total Ω (fun x => a x + b x) = total Ω a + total Ω b := by
  induction Ω <;> simp_all [total] <;> omega

theorem factor (Ω : List Bits) (a : Bits → Bool) (b : Nat) :
    total Ω (fun x => (a x).toNat * b) = Ω.countP a * b := by
  induction Ω with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons,List.countP_cons] at *
    cases a x <;> simp [ih,Nat.add_mul,Nat.add_comm]

theorem product (Ω : List Bits) (a b : Bits → Bool) :
    pairSum Ω (fun x y => (a x).toNat * (b y).toNat) = Ω.countP a * Ω.countP b := by
  have inner (x : Bits) : total Ω (fun y => (a x).toNat * (b y).toNat) =
      (a x).toNat * Ω.countP b := by
    simpa [Nat.mul_comm] using factor Ω b (a x).toNat
  simp only [pairSum, inner, factor]

theorem add_pairs (Ω : List Bits) (a b : Bits → Bits → Nat) :
    pairSum Ω (fun x y => a x y + b x y) = pairSum Ω a + pairSum Ω b := by
  simp only [pairSum,add_total]

theorem one_hit {Ω : List Bits} (hu : Uniform Ω) {z : Pair} (hi : Independent Ω [z.1,z.2]) :
    4*pairSum Ω (fun x y => (loss z x y).toNat) = Ω.length * Ω.length := by
  obtain ⟨h1,h2⟩ := mass hu hi
  simp only [truth,add_pairs,product]
  calc
    _ = (4 * Ω.countP (corner z)) * (2 * Ω.countP (edge z)) := by
      grind
    _ = _ := by rw [h1,h2]

def tests : List Pair → Bits → Bits → Nat
  | [], _, _ => 0
  | z :: t, x, y => (loss z x y).toNat + tests t x y

theorem zero_total (Ω : List Bits) : total Ω (fun _ => 0) = 0 := by
  induction Ω <;> simp_all [total]

theorem many_hits {Ω : List Bits} (hu : Uniform Ω) (zs : List Pair)
    (hi : ∀ z ∈ zs, Independent Ω [z.1,z.2]) :
    4*pairSum Ω (tests zs) = Ω.length * Ω.length * zs.length := by
  induction zs with
  | nil => simp [tests,pairSum,zero_total]
  | cons z zs ih =>
    have e : tests (z::zs) = fun x y => (loss z x y).toNat + tests zs x y := rfl
    rw [e,add_pairs,Nat.mul_add,one_hit hu (hi z (by simp)),
      ih (fun a ha => hi a (by simp [ha])),List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem spoil_total (Ω : List Bits) (T L : Bits → Bits → Nat) (u : Bits → Nat)
    (h : ∀ x ∈ Ω, ∀ y ∈ Ω, T x y ≤ L x y + 2*u x + 2*u y) :
    pairSum Ω T ≤ pairSum Ω L + 4*(Ω.length*total Ω u) := by
  have row (x : Bits) (hx : x ∈ Ω) (ys : List Bits) (sub : ys ⊆ Ω) :
      total ys (T x) ≤ total ys (L x) + 2*(ys.length*u x) + 2*total ys u := by
    induction ys with
    | nil => simp [total]
    | cons y ys ih =>
      have a := h x hx y (sub (by simp))
      have b := ih (fun _ e => sub (List.mem_cons_of_mem _ e))
      simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
      omega
  have outer (xs : List Bits) (sub : xs ⊆ Ω) :
      total xs (fun x => total Ω (T x)) ≤ total xs (fun x => total Ω (L x)) +
        2*(Ω.length*total xs u) + 2*(xs.length*total Ω u) := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      have a := row x (sub (by simp)) Ω (by simp)
      have b := ih (fun _ e => sub (List.mem_cons_of_mem _ e))
      simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_add] at *
      omega
  have := outer Ω (by simp)
  unfold pairSum
  omega

theorem hits_bound {Ω : List Bits} (hu : Uniform Ω) (pos : 0 < Ω.length) (zs : List Pair)
    (hi : ∀ z ∈ zs, Independent Ω [z.1,z.2]) (L : Bits → Bits → Nat) (u : Bits → Nat)
    (τ : Nat) (losses : 2*pairSum Ω L ≤ Ω.length*(Ω.length*τ))
    (spoil : ∀ x ∈ Ω, ∀ y ∈ Ω, tests zs x y ≤ L x y + 2*u x + 2*u y) :
    Ω.length*zs.length ≤ 2*(Ω.length*τ) + 16*total Ω u := by
  have := spoil_total Ω (tests zs) L u spoil
  have h := many_hits hu zs hi
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_left_comm Ω.length 2,
    Nat.mul_left_comm Ω.length 16]
  omega
end Audit.Guards
