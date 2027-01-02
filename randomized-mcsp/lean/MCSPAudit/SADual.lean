import MCSPAudit.SASpace
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

variable {o : Bits} {bs : List Signal}

theorem inj_map {α β : Type} {f : α → β} {l : List α}
    (nd : l.Nodup) (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih d (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))⟩
    intro h
    obtain ⟨y,hy,e⟩ := List.mem_map.mp h
    exact ne (inj y (by simp [hy]) x (by simp) e ▸ hy)

theorem unmap {α β : Type} {f : α → β} {l : List α} (d : (l.map f).Nodup) :
    l.Nodup ∧ ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at d
    obtain ⟨n,h⟩ := ih d.2
    refine ⟨List.nodup_cons.mpr ⟨fun q => d.1 (List.mem_map_of_mem q),n⟩,?_⟩
    intro x hx y hy eq
    rcases List.mem_cons.mp hx with rfl|u <;> rcases List.mem_cons.mp hy with rfl|v
    · rfl
    · exact False.elim (d.1 (List.mem_map.mpr ⟨_,v,eq.symm⟩))
    · exact False.elim (d.1 (List.mem_map.mpr ⟨_,u,eq⟩))
    · exact h _ u _ v eq

def Has (o : Bits) (Ω : List Bits) (y : Signal) :=
  ∃ c : Signal, Linear c ∧ normalized o Ω c = y
noncomputable def pick (o : Bits) (Ω : List Bits) (y : Signal) :=
  if h : Has o Ω y then choose h else blank

theorem pick_ok {y} (h : Has o Ω y) :
    Linear (pick o Ω y) ∧ normalized o Ω (pick o Ω y) = y := by
  rw [pick,dif_pos h]; exact choose_spec h

structure Dual (Ω : List Bits) (o : Bits) (bs : List Signal) : Prop where
  nd : (bs.map (normalized o Ω)).Nodup
  lin : ∀ c ∈ bs, Linear c
  full : ∀ c, Linear c → normalized o Ω c ∈ bs.map (normalized o Ω)

theorem dual_exists (nd : ids.Nodup) (pr : Spec.projects Ω ids r) (big : 2 ≤ r)
    (o : Bits) : ∃ rest, Dual Ω o (Spec.basis ids rest) := by
  let raw := ids.map Spec.raw
  let n := normalized o Ω
  have d : (raw.map n).Nodup := by
    unfold raw
    rw [List.map_map]
    apply inj_map nd
    intro i hi j hj e
    apply byContradiction
    intro ne
    let z := fun k => o k ^^ (k == i)
    obtain ⟨x,hx,t⟩ := pr [i,j] (by simp [hi,hj]) big z
    have a := t i (by simp)
    have b := t j (by simp)
    have q := norm_eq.mp e x hx
    change (x i ^^ o i) = (x j ^^ o j) at q
    simp [← a,← b,z,beq_eq_false_iff_ne.mpr (Ne.symm ne)] at q
  obtain ⟨all,cover⟩ := finite_patterns Ω
  obtain ⟨l,u,v⟩ := unique_list all (fun y => Has o Ω y ∧ y ∉ raw.map n) (by
    rintro y ⟨⟨c,_,rfl⟩,_⟩
    exact cover _ (fun x hx => by simp [normalized,hx]))
  have e : (l.map (pick o Ω)).map n = l := by
    rw [List.map_map]
    exact List.map_congr_left (g := id) (fun y hy => (pick_ok ((v y).mp hy).1).2)
      |>.trans (List.map_id _)
  have eq : (Spec.basis ids (l.map (pick o Ω))).map n = raw.map n ++ l := by
    simp only [Spec.basis,List.map_append,e,raw]
  refine ⟨l.map (pick o Ω),?_,?_,?_⟩
  · rw [eq]
    exact List.nodup_append.mpr ⟨d,u,fun a ha b hb h =>
      ((v b).mp hb).2 (h ▸ ha)⟩
  · intro c hc
    rcases List.mem_append.mp hc with a|b
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp a; exact fun _ _ => rfl
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp b; exact (pick_ok ((v y).mp hy).1).1
  · intro c hc
    rw [eq,List.mem_append,v]
    exact or_iff_not_imp_left.mpr (fun h => ⟨⟨c,hc,rfl⟩,h⟩)

end Audit.Sampling
