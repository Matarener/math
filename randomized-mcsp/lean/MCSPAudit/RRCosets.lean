import MCSPAudit.RRPlace
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}

theorem map_on {l : List R} (nd : l.Nodup) (f : R → β)
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih n (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))⟩
    intro e
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp e
    exact ne ((inj x (by simp [hx]) a (by simp) eq) ▸ hx)

variable (A : Pointed β R)

/-- Enumerate translates of a set in the kernel of a linear functional. -/
theorem cosets (l : List R) (nd : l.Nodup) (tag : R → Symbol) (u : Symbol → R)
    (eq : ∀ x ∈ l, ∀ c, tag (A.plus x (u c)) = c) :
    ∃ r : List R, r.Nodup ∧ r.length = l.length*512 ∧
      ∀ z, z ∈ r ↔ ∃ x ∈ l, ∃ c, A.plus x (u c) = z := by
  obtain ⟨B,hB⟩ := cardinal
  let pairs := l.flatMap (fun x => B.pts.map (fun c => (x,c)))
  let f := fun p : R × Symbol => A.plus p.1 (u p.2)
  have mem (x c) : (x,c) ∈ pairs ↔ x ∈ l := by
    constructor
    · intro h
      obtain ⟨y,hy,w⟩ := List.mem_flatMap.mp h
      obtain ⟨d,_,e⟩ := List.mem_map.mp w
      have a : y = x := congrArg Prod.fst e
      exact a ▸ hy
    · intro h
      exact List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr ⟨_,B.full c,rfl⟩⟩
  refine ⟨pairs.map f,map_on (cross_nd nd B.nd) f ?_,?_,?_⟩
  · rintro ⟨x,c⟩ hx ⟨y,d⟩ hy h
    change A.plus x (u c) = A.plus y (u d) at h
    have e : c = d := by rw [← eq x ((mem _ _).mp hx) c,h,eq y ((mem _ _).mp hy)]
    subst d
    have k : x = y := by rw [← A.back x (u c),h,A.back]
    rw [k]
  · rw [List.length_map]
    exact X7.flat_size _ _ _ (by simp [hB])
  · intro z
    constructor
    · intro h
      obtain ⟨⟨x,c⟩,hx,e⟩ := List.mem_map.mp h
      exact ⟨x,(mem _ _).mp hx,c,e⟩
    · rintro ⟨x,hx,c,rfl⟩
      exact List.mem_map.mpr ⟨(x,c),(mem x c).mpr hx,rfl⟩

noncomputable def gaps : Nat → Nat
  | 0 => 0
  | n+1 => gaps n + if occurs A (n+1) then 0 else 1

theorem gap_le (n : Nat) : gaps A n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [gaps]; split <;> omega

theorem gap_mono {a b} (h : a ≤ b) : gaps A a ≤ gaps A b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [gaps]; omega

def EnumL (n : Nat) (l : List R) :=
  l.Nodup ∧ (∀ f, f ∈ l ↔ InL A n f) ∧ l.length = 512^(n+1-gaps A n)

end Audit.C8.RR
