import MCSPAudit.AffineSample
namespace Audit.Spec.Test
open Packing Program Guards
abbrev Word := Column → Bool

structure Space (C : Word → Prop) : Prop where
  zero : C (fun _ => false)
  xor : ∀ a b, C a → C b → C (fun j => a j ^^ b j)

def restrictTo (ids : List Nat) (x : Bits) : Bits := fun i => one ids i && x i

theorem linear_word {C : Word → Prop} (space : Space C) (ids : List Nat) (nd : ids.Nodup)
    (x : Column → Bits) (input : ∀ i ∈ ids, C (fun j => x j i))
    (f : Signal) (lin : Linear f) : C (fun j => f (restrictTo ids (x j))) := by
  induction ids with
  | nil =>
    have n : f (fun _ => false) = false := by
      have e := lin (fun _ => false) (fun _ => false)
      simpa [add] using e
    have e (j) : restrictTo [] (x j) = fun _ => false := by funext i; simp [restrictTo,one]
    simp only [e,n]
    exact space.zero
  | cons i t ih =>
    obtain ⟨ne,nt⟩ := List.nodup_cons.mp nd
    let unit : Bits := fun k => decide (k = i)
    have e (j) : restrictTo (i::t) (x j) =
        add (times (x j i) unit) (restrictTo t (x j)) := by
      funext k
      by_cases h : k = i
      · simp [h,restrictTo,one,unit,ne,add,times]
      · simp [restrictTo,one,unit,h,add,times]
    have first : C (fun j => x j i && f unit) := by
      cases f unit
      · simpa using space.zero
      · simpa using input i List.mem_cons_self
    have tail := ih nt (fun k hk => input k (List.mem_cons_of_mem _ hk))
    simp only [e,lin _,scalar lin]
    exact space.xor _ _ first tail

def weight (js : List Column) (x : Word) := sm js (fun j => if x j then 1 else 0)

/-- The distance hypothesis is imposed on a linear space containing
all coordinatewise products of codewords, independently of characters. -/
structure SquareCode (ids : List Nat) (js : List Column) (D : Int)
    (C S : Word → Prop) : Prop where
  code : Space C
  square : Space S
  product : ∀ a b, C a → C b → S (fun j => a j && b j)
  left : ∀ i ∈ ids, C (fun j => j.a i)
  right : ∀ i ∈ ids, C (fun j => j.b i)
  distance : ∀ x, S x → (∃ j ∈ js, x j = true) → D ≤ weight js x

def failure (ids : List Nat) (f : Signal) (j : Column) :=
  f (mc ids j) ^^ (f (ma ids j) && f (mb ids j))

variable {ids : List Nat} {js : List Column} {D : Int} {C S : Word → Prop}

theorem in_square (code : SquareCode ids js D C S) (nd : ids.Nodup)
    (f : Signal) (lin : Linear f) : S (failure ids f) := by
  have a := linear_word code.code ids nd Column.a code.left f lin
  have b := linear_word code.code ids nd Column.b code.right f lin
  have c := linear_word code.square ids nd (fun j i => j.a i && j.b i)
    (fun i hi => code.product _ _ (code.left i hi) (code.right i hi)) f lin
  have e (j : Column) : restrictTo ids (fun i => j.a i && j.b i) = mc ids j := by
    funext i
    simp only [restrictTo,mc,ma,mb]
    cases one ids i <;> simp
  simp only [e] at c
  exact code.square.xor _ _ c (code.product _ _ a b)

theorem from_square {Ω : List Bits} (code : SquareCode ids js D C S) (nd : ids.Nodup)
    (hu : Uniform Ω) (reach : ∀ j ∈ js, ∀ p ∈ draws, ∃ x ∈ Ω, move ids j p x ∈ Ω)
    (pos : 0 < D) (le : D ≤ mass js) (rest : List Signal) (t : Table Ω (basis ids rest))
    (lin : ∀ f ∈ rest, Linear f)
    (detect : ∀ f ∈ rest, f (one ids) = true → ∃ j ∈ js,
      f (mc ids j) ≠ (f (ma ids j) && f (mb ids j))) :
    Data Ω ids js D := by
  refine ⟨hu,reach,pos,le,rest,t,lin,?_⟩
  intro f hf odd
  obtain ⟨j,hj,ne⟩ := detect f hf odd
  have h := code.distance _ (in_square code nd f (lin f hf)) ⟨j,hj,by simp [failure,ne]⟩
  have e : bad ids js f = weight js (failure ids f) := by
    apply seq
    intro u _
    simp only [failure,defect]
    have aux : ∀ a b : Bool, (if a=b then (0:Int) else 1) = if a ^^ b then 1 else 0 := by decide
    exact aux _ _
  rwa [e]
end Audit.Spec.Test
