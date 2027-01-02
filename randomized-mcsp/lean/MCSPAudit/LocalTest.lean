import MCSPAudit.Section4
namespace Audit.Spec.Test
open Program Packing

/-- Uniform coefficient triples for 1, A, B. Duplicates of a mask are kept. -/
abbrev Triple := Bool × Bool × Bool
def triples : List Triple :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]
def draws := triples.flatMap (fun u => triples.map (fun v => (u,v)))
abbrev Draw := Triple × Triple
def ev (u : Triple) (a b : Bool) := u.1 ^^ (u.2.1 && a) ^^ (u.2.2 && b)
def test (p : Draw) (a b : Bool) := !(ev p.1 a b && ev p.2 a b)

def poly (p : Draw) (l a b c : Bool) :=
  let k := test p false false
  let u := k ^^ test p true false
  let v := k ^^ test p false true
  let w := k ^^ u ^^ v ^^ test p true true
  (k && l) ^^ (u && a) ^^ (v && b) ^^ (w && c)

def blockSum (l a b c : Bool) :=
  sm draws (fun p => sign (poly p l a b c))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem local_spectrum (l a b c : Bool) :
    blockSum l a b c =
      if l then (if c = (a && b) then -32 else -8)
      else (if !a && !b && !c then 64 else 16) := by
  cases l <;> cases a <;> cases b <;> cases c <;> decide

theorem polynomial (p : Draw) (a b : Bool) :
    test p a b = poly p true a b (a && b) := by
  unfold poly
  cases a <;> cases b <;> simp <;> grind

structure Column where
  a : Bits
  b : Bits

def one (ids : List Nat) : Bits := fun i => decide (i ∈ ids)
def ma (ids : List Nat) (j : Column) : Bits := fun i => one ids i && j.a i
def mb (ids : List Nat) (j : Column) : Bits := fun i => one ids i && j.b i
def mc (ids : List Nat) (j : Column) : Bits := fun i => ma ids j i && mb ids j i
def mask (ids : List Nat) (j : Column) (p : Draw) : Bits :=
  fun i => one ids i && test p (j.a i) (j.b i)
def times (b : Bool) (x : Bits) : Bits := fun i => b && x i
def Linear (f : Signal) := ∀ x y : Bits, f (add x y) = (f x ^^ f y)

theorem scalar {f : Signal} (h : Linear f) (b : Bool) (x : Bits) :
    f (times b x) = (b && f x) := by
  cases b
  · have e : times false x = add x x := by funext i; simp [times,add]
    rw [e,h]; simp
  · simp [show times true x = x by funext i; simp [times]]

theorem action (ids : List Nat) (j : Column) (p : Draw) (f : Signal) (h : Linear f) :
    f (mask ids j p) = poly p (f (one ids)) (f (ma ids j)) (f (mb ids j)) (f (mc ids j)) := by
  let k := test p false false
  let u := k ^^ test p true false
  let v := k ^^ test p false true
  let w := k ^^ u ^^ v ^^ test p true true
  have e : mask ids j p = add (add (add (times k (one ids)) (times u (ma ids j)))
      (times v (mb ids j))) (times w (mc ids j)) := by
    funext i
    simp only [mask,add,times,mc,ma,mb]
    cases one ids i
    · simp
    · simpa only [Bool.true_and] using polynomial p (j.a i) (j.b i)
  rw [e,h,h,h,scalar h,scalar h,scalar h,scalar h]
  rfl
end Audit.Spec.Test
