import MCSPAudit.Literal
namespace Audit.Spec
open Packing
abbrev Noise := List (Bits → Bits)
def raw (i : Nat) : Signal := fun x => x i
def basis (ids : List Nat) (rest : List Signal) := ids.map raw ++ rest

theorem sperm {α : Type} {l r : List α} (p : l.Perm r) (f : α → Int) : sm l f = sm r f := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [sc,sc,ih]
  | swap => rw [sc,sc,sc,sc]; grind
  | trans _ _ ih j => exact ih.trans j

/-- A finite character table. Multiplying by a separating character
permutes the rows, possibly up to row signs on a translated coset. -/
structure Table (Ω : List Bits) (bs : List Signal) : Prop where
  nd : Ω.Nodup
  size : mass bs = mass Ω
  flip : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ∃ π : Signal → Signal, (bs.map π).Perm bs ∧
    ∀ c ∈ bs, sign (π c x)*sign (π c y) = -(sign (c x)*sign (c y))

variable {Ω : List Bits} {bs : List Signal}
theorem off (t : Table Ω bs) {x y : Bits} (hx : x ∈ Ω) (hy : y ∈ Ω) (ne : x ≠ y) :
    sm bs (fun c => sign (c x)*sign (c y)) = 0 := by
  obtain ⟨π,p,k⟩ := t.flip x hx y hy ne
  have a := sperm p (fun c => sign (c x)*sign (c y))
  rw [smap,seq bs (g := fun c => (-1)*(sign (c x)*sign (c y))) (by
    intro c hc; simpa using k c hc),sl] at a
  omega

theorem invert (t : Table Ω bs) (f : Signal) {y : Bits} (hy : y ∈ Ω) :
    sm bs (fun c => dot Ω f c * sign (c y)) = mass Ω * sign (f y) := by
  classical
  unfold dot
  simp only [← sr]
  rw [swap]
  have p := List.perm_cons_erase hy
  rw [sperm p,sc]
  have e : sm (Ω.erase y) (fun x => sm bs
      (fun c => sign (f x)*sign (c x)*sign (c y))) = 0 := by
    rw [seq _ (g := fun _ => 0) (by
      intro x hx
      have ne : x ≠ y := by
        intro a; subst x
        exact (List.nodup_cons.mp (p.nodup t.nd)).1 hx
      have hx' := p.mem_iff.mpr (List.mem_cons_of_mem y hx)
      simp only [Int.mul_assoc,sl,off t hx' hy ne,Int.mul_zero]),konst,Int.mul_zero]
  rw [e]
  simp only [Int.mul_assoc,sprod,Int.mul_one,konst,t.size,Int.add_zero]

theorem parseval (t : Table Ω bs) (f : Signal) :
    sm bs (fun c => dot Ω f c ^ 2) = mass Ω ^ 2 := by
  calc
    _ = sm bs (fun c => sm Ω (fun x => sign (f x)*(dot Ω f c * sign (c x)))) := by
      apply seq
      intro c _
      simp only [Int.mul_left_comm (sign (f _)) (dot Ω f c),sl]
      change dot Ω f c ^ 2 = dot Ω f c * dot Ω f c
      grind
    _ = sm Ω (fun _ => mass Ω) := by
      rw [swap]
      apply seq
      intro x hx
      rw [sl,invert t f hx,Int.mul_left_comm,sprod,Int.mul_one]
    _ = _ := by rw [konst]; grind

def joint (Ω : List Bits) (ns : Noise) (F : Bits → Bits → Int) :=
  sm Ω (fun x => sm ns (fun u => F x (u x)))
def corr (Ω : List Bits) (ns : Noise) (f : Signal) :=
  joint Ω ns (fun x y => sign (f x)*sign (f y))
def eigen (Ω : List Bits) (ns : Noise) (c : Signal) (v : Int) :=
  ∀ x ∈ Ω, sm ns (fun u => sign (c (u x))) = v * sign (c x)

theorem diagonal (t : Table Ω bs) (ns : Noise) (closed : ∀ u ∈ ns, ∀ x ∈ Ω, u x ∈ Ω)
    (v : Signal → Int) (eig : ∀ c ∈ bs, eigen Ω ns c (v c)) (f : Signal) :
    mass Ω * corr Ω ns f = sm bs (fun c => v c * dot Ω f c ^ 2) := by
  unfold corr joint
  rw [← sl]
  calc
    _ = sm Ω (fun x => sm bs (fun c => (v c*dot Ω f c)*(sign (f x)*sign (c x)))) := by
      apply seq
      intro x hx
      rw [← sl]
      calc
        _ = sm ns (fun u => sm bs (fun c => (sign (f x)*dot Ω f c)*sign (c (u x)))) := by
          apply seq
          intro u hu
          simp only [Int.mul_assoc,sl,invert t f (closed u hu x hx)]
          grind
        _ = _ := by
          rw [swap]
          apply seq
          intro c hc
          rw [sl,eig c hc x hx]; grind
    _ = _ := by
      rw [swap]
      apply seq
      intro c _
      rw [sl]
      change v c*dot Ω f c*dot Ω f c = _
      grind
end Audit.Spec
