import MCSPAudit.FieldEnd
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}

/-- Functions regular away from a single rational place Q.
cf f n is the coefficient of t^(-n) at Q, including the constant term.
We only use this fragment of the affine domain and its rational places. -/
structure Pointed (β R : Type) where
  plus : R → R → R
  times : R → R → R
  con : Symbol → R
  pole : R → Nat
  cf : R → Nat → Symbol
  ev : R → β → Symbol
  c0 : ∀ c, pole (con c) = 0
  cterm : ∀ c, cf (con c) 0 = c
  above : ∀ f n, pole f < n → cf f n = nilV
  leading : ∀ f, cf f (pole f) = nilV → f = con nilV
  cf_add : ∀ f h n, cf (plus f h) n = add (cf f n) (cf h n)
  cf_scale : ∀ c f n, cf (times (con c) f) n = mul c (cf f n)
  cancel : ∀ f h, plus f h = con nilV ↔ f = h
  back : ∀ f h, plus (plus f h) h = f
  /-- The valuation law away from zero, with pole order truncated at 0. -/
  principal : ∀ f h, f ≠ con nilV → h ≠ con nilV →
    pole (times f h) = pole f + pole h
  absorbing : ∀ f, times f (con nilV) = con nilV ∧ times (con nilV) f = con nilV
  domain : ∀ f x y, f ≠ con nilV → times f x = times f y → x = y
  ev_con : ∀ c i, ev (con c) i = c
  ev_add : ∀ f h i, ev (plus f h) i = add (ev f i) (ev h i)
  ev_mul : ∀ f h i, ev (times f h) i = mul (ev f i) (ev h i)
  distinct : ∀ i j : β, i ≠ j → ∃ f, ev f i ≠ ev f j

variable (A : Pointed β R)

def InL (n : Nat) (f : R) := A.pole f ≤ n
def occurs (n : Nat) := ∃ f, A.pole f = n

theorem prod_bound (f h : R) : A.pole (A.times f h) ≤ A.pole f + A.pole h := by
  by_cases p : f = A.con nilV
  · rw [p,(A.absorbing h).2,A.c0]; omega
  by_cases q : h = A.con nilV
  · rw [q,(A.absorbing f).1,A.c0]; omega
  exact Nat.le_of_eq (A.principal _ _ p q)

theorem product {a b : Nat} {x y : R} (p : InL A a x) (q : InL A b y) :
    InL A (a+b) (A.times x y) :=
  Nat.le_trans (prod_bound A x y) (Nat.add_le_add p q)

theorem plus_bound {a : Nat} {x y : R} (p : InL A a x) (q : InL A a y) :
    InL A a (A.plus x y) := by
  unfold InL at *
  apply byContradiction
  intro h
  have u := A.leading (A.plus x y) (by
    rw [A.cf_add,A.above x _ (by omega),A.above y _ (by omega)]
    rfl)
  rw [u,A.c0] at h; omega

theorem scalar (c : Symbol) {f n} (h : InL A n f) : InL A n (A.times (A.con c) f) := by
  have u := prod_bound A (A.con c) f
  rw [A.c0] at u
  unfold InL at *; omega

theorem lower {n f} (h : InL A (n+1) f) (z : A.cf f (n+1) = nilV) :
    InL A n f := by
  unfold InL at *
  by_cases e : A.pole f = n+1
  · have k := A.leading f (by rwa [e])
    rw [k,A.c0]; omega
  · omega

theorem constants {f} (h : InL A 0 f) : f = A.con (A.cf f 0) := by
  apply (A.cancel _ _).mp
  apply A.leading
  have u := plus_bound A h (show InL A 0 (A.con (A.cf f 0)) from Nat.le_of_eq (A.c0 _))
  rw [Nat.eq_zero_of_le_zero u,A.cf_add,A.cterm,field.char_two]

theorem monic {n} (oc : occurs A (n+1)) :
    ∃ f, InL A (n+1) f ∧ A.cf f (n+1) = F512.one := by
  obtain ⟨x,q⟩ := oc
  have h : A.cf x (n+1) ≠ nilV := by
    intro e
    have z := lower A (f := x) (Nat.le_of_eq q) e
    unfold InL at z; omega
  obtain ⟨c,hc⟩ := inverse _ h
  exact ⟨_,scalar A c (f := x) (Nat.le_of_eq q),by rw [A.cf_scale,comm,hc]⟩

end Audit.C8.RR
