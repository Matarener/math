import MCSPAudit.XWalk
namespace Audit.X7
open Packing Col
variable {ids : Row} {vs core : Rows} {r F : Nat}

theorem split_paths (nd : ids.Nodup) (far : Dist ids r vs)
    {a b c z : Row} {i k : Nat} {s t : Row}
    (e : Edge ids vs a b i) (f : Edge ids vs a c k)
    (p : Walk ids vs b z s) (q : Walk ids vs c z t)
    (hp : s.head? ≠ some i) (hq : t.head? ≠ some k)
    (len : s.length+t.length+2 ≤ r) : i = k := by
  have u := Walk.step e p hp
  have v := Walk.step f q hq
  have ns : i ∉ s := fun hi => hp (clean nd far p (by omega) i hi e.stop)
  have l := path u
  have m := path v
  have y := force_zero nd far (List.append_subset.mpr ⟨l.1,m.1⟩)
    (by simp; omega) (by
      intro w hw
      rw [parity_append,l.2 w hw,m.2 w hw]; simp) i
  have h : mask (i::s) i = true := by
    have d : coeff i s = false := Bool.eq_false_iff.mpr (fun q => ns (coeff_mem q))
    change ((i == i) ^^ coeff i s) = true; simp [d]
  change parity (unitMask i) _ = false at y
  rw [parity_append] at y
  change (mask (i::s) i ^^ mask (k::t) i) = false at y
  have k1 : mask (k::t) i = true := by rw [h] at y; simpa using y
  have := clean nd far v (by simp; omega) i (coeff_mem k1) e.start
  simpa [eq_comm] using this

def Thick (ids : Row) (vs core : Rows) (F : Nat) :=
  ∀ a ∈ core, ∃ es : Row, es.Nodup ∧ F < es.length ∧
    ∀ i ∈ es, ∃ b ∈ core, Edge ids vs a b i

theorem grow (nd : ids.Nodup) (far : Dist ids r vs) (th : Thick ids vs core F)
    (j : Nat) (len : 2*j ≤ r) (a : Row) (ha : a ∈ core) (ban : Nat) :
    ∃ ends : Rows, ends.Nodup ∧ ends ⊆ core ∧ F^j ≤ ends.length ∧
      ∀ z ∈ ends, ∃ t, Walk ids vs a z t ∧ t.length = j ∧ t.head? ≠ some ban := by
  induction j generalizing a ban with
  | zero =>
    refine ⟨[a],by simp,by simp [ha],by simp,?_⟩
    intro z hz; simp at hz; subst z; exact ⟨[],.nil a,rfl,by simp⟩
  | succ j ih =>
    obtain ⟨es,n,le,go⟩ := th _ ha
    have build (l : Row) (nl : l.Nodup) (sub : l ⊆ es) :
        ∃ ends : Rows, ends.Nodup ∧ ends ⊆ core ∧ F^j*l.length ≤ ends.length ∧
          ∀ z ∈ ends, ∃ i ∈ l, ∃ b t, Edge ids vs a b i ∧ Walk ids vs b z t ∧
            t.length = j ∧ t.head? ≠ some i := by
      induction l with
      | nil => exact ⟨[],by simp⟩
      | cons i l il =>
        obtain ⟨ne,nt⟩ := List.nodup_cons.mp nl
        obtain ⟨hi,st⟩ := List.cons_subset.mp sub
        obtain ⟨b,hb,e⟩ := go i hi
        obtain ⟨xs,nx,sx,lx,walk⟩ := ih (by omega) b hb i
        obtain ⟨ys,ny,sy,ly,w⟩ := il nt st
        refine ⟨xs++ys,List.nodup_append.mpr ⟨nx,ny,?_⟩,List.append_subset.mpr ⟨sx,sy⟩,?_,?_⟩
        · intro x hx y hy eq
          subst y
          obtain ⟨s,p,ls,ps⟩ := walk x hx
          obtain ⟨k,hk,c,t,f,q,lt,qt⟩ := w x hy
          exact ne ((split_paths nd far e f p q ps qt (by omega)).symm ▸ hk)
        · rw [List.length_cons,List.length_append,Nat.mul_succ]; omega
        · intro z hz
          rcases List.mem_append.mp hz with x|y
          · obtain ⟨t,p,v,u⟩ := walk z x
            exact ⟨i,List.mem_cons_self,b,t,e,p,v,u⟩
          · obtain ⟨k,hk,v⟩ := w z y
            exact ⟨k,List.mem_cons_of_mem _ hk,v⟩
    obtain ⟨ends,nod,sub,l,w⟩ := build (es.erase ban) (n.erase _) List.erase_subset
    refine ⟨ends,nod,sub,?_,?_⟩
    · rw [Nat.pow_succ]
      apply Nat.le_trans _ l
      apply Nat.mul_le_mul_left
      by_cases h : ban ∈ es
      · rw [List.length_erase_of_mem h]; omega
      · rw [List.erase_of_not_mem h]; omega
    · intro z hz
      obtain ⟨i,hi,b,t,e,p,k,h⟩ := w z hz
      have q : i ≠ ban := by intro eq; subst i; exact n.not_mem_erase hi
      exact ⟨i::t,.step e p h,by simp [k],by simp [q]⟩
end Audit.X7
