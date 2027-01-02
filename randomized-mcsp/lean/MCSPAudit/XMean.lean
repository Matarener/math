import MCSPAudit.XRaw
namespace Audit.X7
open Packing Program
open Spec (sm mass sign sle seq konst sa sl sr)
open Spec.Test (Linear restrictTo one)

theorem avg_raw {ids : Row} (nd : ids.Nodup) {i} (hi : i ∈ ids) :
    2*avg ids (raw i) = -H ids := by
  induction ids with
  | nil => contradiction
  | cons j t ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    rw [recurrence _ (fun _ _ => rfl),scale]
    rcases List.mem_cons.mp hi with rfl|m
    · have a : avg t (raw i) = H t := by
        unfold avg H
        rw [seq _ (g := fun _ => 1) (by
          intro x hx
          have q := Bool.eq_false_iff.mpr (fun e => ne (sample_closed _ _ hx i e))
          simp [raw,q,sign]),konst,Int.mul_one]
      simp [raw,unitMask] at *
      omega
    · have k : j ≠ i := by intro e; subst j; contradiction
      have y : raw i (unitMask j) = false := beq_eq_false_iff_ne.mpr k
      rw [y,if_neg (by decide)]
      have := ih n m
      omega

theorem base_linear {ids f} (h : Base ids f) : Linear f ∧ Local ids f := by
  rcases h with rfl|⟨i,hi,rfl⟩
  · exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  · exact ⟨fun _ _ => rfl,fun x => by simp [restrictTo,one,raw,hi]⟩

theorem lin_avg {ids : Row} (nd : ids.Nodup) {f} (lin : Linear f) :
    -H ids ≤ 2*avg ids f := by
  have := positive ids
  rcases classification ids nd f lin with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩ <;> omega

def mean (ids : Row) (fs : Forms) := sm (sample ids) (fun x => (act fs x : Int))
theorem mean_cons (ids : Row) (f : Signal) (fs : Forms) :
    2*mean ids (f::fs) = H ids - avg ids f + 2*mean ids fs := by
  have e (x) : 2*((f x).toNat : Int) = 1-sign (f x) := by cases f x <;> decide
  unfold mean H avg
  simp only [act_cons,Int.natCast_add,sa]
  rw [Int.mul_add,← sl]
  simp only [e,Spec.ss,konst,Int.mul_one]

theorem mean_up (ids : Row) (fs : Forms) (d : Int) (h : ∀ f ∈ fs,
    8*(H ids-avg ids f) ≤ d*H ids) :
    16*mean ids fs ≤ d*H ids*mass fs := by
  induction fs with
  | nil => simp [mean,act,mass,konst]
  | cons f t ih =>
    have a := h f List.mem_cons_self
    have b := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    have := mean_cons ids f t
    rw [show mass (f::t) = mass t + 1 by simp [mass],Int.mul_add,Int.mul_one]
    omega

theorem mean_raw (ids : Row) (nd : ids.Nodup) :
    4*sm (sample ids) (fun x => (weight ids x : Int)) = 3*H ids*mass ids := by
  have e (t : Row) (sub : t ⊆ ids) : 4*mean ids (t.map raw) = 3*H ids*mass t := by
    induction t with
    | nil => simp [mean,act,mass,konst]
    | cons i t ih =>
      obtain ⟨m,u⟩ := List.cons_subset.mp sub
      have := avg_raw nd m
      have := ih u
      have := mean_cons ids (raw i) (t.map raw)
      rw [List.map_cons,show mass (i::t) = mass t + 1 by simp [mass],Int.mul_add,Int.mul_one]
      omega
  have q := e ids (List.Subset.refl _)
  unfold mean act at q
  simp only [List.countP_map] at q
  exact q

theorem branch {ids fs ex M s r} (l : Layout (Heavy ids) (Base ids) s fs M ex)
    (nd : ids.Nodup) (far : Far ids r fs) (linear : ∀ f ∈ fs, Linear f) :
    (r+1 : Int)*mass ex ≤ 4*((r+1 : Int)*((s : Int)-2*mass ids)) +
      8*((r+1 : Int)*mass fs) + 8*mass ids := by
  have lo := sle (sample ids) (fun x hx =>
    Int.ofNat_le.mpr (point l nd far x (sample_closed _ _ hx)))
  simp only [Int.natCast_add,Int.natCast_mul,sa,sr,sl] at lo
  have a := mean_up ids M.flatten 12 (fun f hf => by
    have := lin_avg nd (base_linear (l.leaves f hf)).1; omega)
  have b := mean_up ids ex 9 (fun f hf => by have := l.extra f hf; unfold Heavy at this; omega)
  have c := mean_up ids fs 12 (fun f hf => by have := lin_avg nd (linear f hf); omega)
  have d := mean_raw ids nd
  have h := positive ids
  have p : 0 ≤ (r+1 : Int) := by omega
  have size : mass M.flatten + mass ex ≤ (s : Int) + mass fs := by
    unfold mass; have := l.size; omega
  have q := Int.mul_le_mul_of_nonneg_left size (Int.le_of_lt h)
  have up : 16*(mean ids M.flatten+mean ids ex+mean ids fs) ≤
      12*H ids*((s : Int)+2*mass fs)-3*H ids*mass ex := by grind
  have high := Int.mul_le_mul_of_nonneg_right up p
  unfold mean at high
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (by decide : (0:Int) < 3) h)
  have mid := Int.mul_le_mul_of_nonneg_left lo (by decide : (0:Int) ≤ 16)
  have aux (u v w A B D J h : Int)
      (p1 : 4*u = 3*h*A)
      (p2 : 16*(2*u*w) ≤ 16*(2*u+v*w))
      (p3 : 16*v*w ≤ (12*h*(D+2*B)-3*h*J)*w) :
      3*h*(w*J) ≤ 3*h*(4*(w*(D-2*A))+8*(w*B)+8*A) := by
    rw [Int.mul_add 16,← Int.mul_assoc 16 v] at p2
    have t := Int.le_trans p2 (Int.add_le_add_left p3 _)
    rw [show 16*(2*u*w) = 8*(4*u)*w by grind,show 16*(2*u) = 8*(4*u) by grind,p1] at t
    grind
  exact aux _ _ _ _ _ _ _ _ d mid high
end Audit.X7
