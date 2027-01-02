import MCSPAudit.SAHistory
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

variable {base l : List Bits}

theorem serialize (h : History base l) {x : Bits} (hx : x ∈ l ++ base)
    {m : List Bits} (nd : m.Nodup) : Encodes base l m x := by
  induction h generalizing x m with
  | nil => exact reference nd (List.mem_append.mpr (.inr (by simpa using hx)))
  | @step l a b g _ ha hb ih =>
    by_cases old : x ∈ l ++ base
    · obtain ⟨d,p,v,u,t,e,f,z,j,k⟩ := ih old nd
      exact ⟨d,p,v,fun _ y => List.mem_cons_of_mem _ (u y),t,e,f,z,j,k⟩
    by_cases seen : x ∈ m
    · exact reference nd (List.mem_append.mpr (.inl seen))
    have eq : x = gate g a b := (List.mem_cons.mp hx).resolve_right old
    subst x
    obtain ⟨d,p,v,u,t,e,f,z,j,k⟩ := ih ha nd
    obtain ⟨D,P,V,U,T,E,F,Z,J,K⟩ := ih hb t
    refine ⟨gate g a b :: (D ++ d),p ++ (P ++ [some g]),v ++ V,?_,?_,?_,?_,?_,?_,?_⟩
    · intro y h
      rcases List.mem_cons.mp h with rfl|z
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (Or.elim (List.mem_append.mp z) (fun t => U t) (fun t => u t))
    · rw [List.cons_append,List.append_assoc,List.nodup_cons]
      refine ⟨?_,T⟩
      intro z
      rcases List.mem_append.mp z with y|z
      · exact old (List.mem_append.mpr (.inl (U y)))
      rcases List.mem_append.mp z with y|z
      · exact old (List.mem_append.mpr (.inl (u y)))
      exact seen z
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega
    · simp only [List.length_append,List.length_cons]; omega
    · simp [List.countP_append,z,Z]; omega
    · intro i hi
      simp only [List.length_append,List.length_cons]
      rcases List.mem_append.mp hi with c|c
      · have := j i c; omega
      have := J i c
      rw [List.length_append] at this; omega
    · intro stack refs
      rw [List.append_assoc,append_prog,k,append_prog,K]
      simp [program,execute]

def unpack (base : List Bits) (ops : List Token) (v : Row) : Bits :=
  (program base ops ⟨[],[],v⟩).stack.headD zero

theorem description {x : Bits} {inputs : List Bits} {s : Nat} (hx : Yes ids inputs s x) :
    ∃ (p : List Token) (v : Row), p.length ≤ 2*s+1 ∧ v.length ≤ s+1 ∧ p.countP Option.isSome ≤ s ∧
      (∀ i ∈ v, i < s + (start inputs).length) ∧ clamp ids (unpack (start inputs) p v) = x := by
  obtain ⟨V,t,y,hy,rfl⟩ := hx
  have b : ∀ a, initial inputs a → a ∈ [] ++ start inputs := by
    rintro a (rfl|rfl|⟨z,hz,rfl|rfl⟩) <;> simp [start]
    · exact .inr (.inr (.inl hz))
    exact .inr (.inr (.inr ⟨z,hz,rfl⟩))
  obtain ⟨l,h,e,m⟩ := history t .nil b
  obtain ⟨d,p,v,u,T,E,F,Z,J,K⟩ := serialize h (m y hy) (m := []) (by simp)
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at T J e
  have := C8.fits T u
  refine ⟨p,v,by omega,by omega,by omega,fun i hi => by have := J i hi; omega,?_⟩
  have q := K [] []
  simp only [List.append_nil] at q
  rw [unpack,q]
  rfl

end Audit.Sampling
