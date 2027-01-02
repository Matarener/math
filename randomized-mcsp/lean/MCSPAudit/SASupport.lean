import MCSPAudit.SACompile
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

def combo : List Bits → Bits → Prop
  | [], y => y = zero
  | a::l,y => ∃ t, combo l t ∧ (y = t ∨ y = add a t)

theorem empty_sum (l) : combo l zero := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ⟨zero,ih,.inl rfl⟩

theorem term {l : List Bits} {x} (h : x ∈ l) : combo l x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl|k
    · exact ⟨zero,empty_sum l,.inr (plus_zero _).symm⟩
    · exact ⟨_,ih k,.inl rfl⟩

theorem combine {l x y} (a : combo l x) (b : combo l y) : combo l (add x y) := by
  induction l generalizing x y with
  | nil =>
    change x = zero at a
    change y = zero at b
    change add x y = zero
    rw [a,b,plus_zero]
  | cons v l ih =>
    obtain ⟨s,h,e⟩ := a
    obtain ⟨t,k,f⟩ := b
    refine ⟨_,ih h k,?_⟩
    rcases e with rfl|rfl <;> rcases f with rfl|rfl
    · exact .inl rfl
    · right; funext i; simp [add,Bool.xor_left_comm]
    · right; funext i; simp [add]
    · left; funext i; simp [add,Bool.xor_left_comm]

variable {U : Bank} {js : List Column} {x : Bits}
def terms (ids : Row) (js : List Column) :=
  one ids :: (js.map (ma ids) ++ js.map (mb ids) ++ js.map (mc ids))

theorem express (h : Span ids js x) : combo (terms ids js) x := by
  have m (f : Column → Bits) (j) (hj : j ∈ js) : f j ∈ js.map f :=
    List.mem_map_of_mem hj
  induction h with
  | unit => exact term List.mem_cons_self
  | left hj => exact term (by simp only [terms,List.mem_cons,List.mem_append]; exact .inr (.inl (.inl (m _ _ hj))))
  | right hj => exact term (by simp only [terms,List.mem_cons,List.mem_append]; exact .inr (.inl (.inr (m _ _ hj))))
  | product hj => exact term (by simp only [terms,List.mem_cons,List.mem_append]; exact .inr (.inr (m _ _ hj)))
  | plus _ _ p q => exact combine p q

theorem compute {l : List Bits} (z : U zero) (a : ∀ t ∈ l, available U ids t)
    (c : combo l x) : ∃ V, Build U V l.length ∧ available V ids x := by
  induction l generalizing x with
  | nil =>
    change x = zero at c
    exact ⟨U,.nil _,zero,z,by rw [c]; funext i; simp [clamp,zero]⟩
  | cons t l ih =>
    obtain ⟨y,h,e⟩ := c
    obtain ⟨V,b,k⟩ := ih (fun t ht => a t (List.mem_cons_of_mem _ ht)) h
    rcases e with rfl|rfl
    · exact ⟨V,.pad b,k⟩
    obtain ⟨w,p,rfl⟩ := (a t List.mem_cons_self).mono b
    obtain ⟨v,q,rfl⟩ := k
    have last : Build V (save V (gate Bool.xor w v)) 1 := .next _ p q (.nil _)
    refine ⟨save V (gate Bool.xor w v),by simpa [Nat.add_comm] using b.chain last,gate Bool.xor w v,.inr rfl,?_⟩
    funext i
    simp only [clamp,gate,add]
    cases one ids i <;> simp

theorem assemble (z : U zero) (u : U (fun _ => true))
    (a : ∀ j ∈ js, U j.a ∧ U j.b) (h : Span ids js x) :
    ∃ V, Build U V (4*js.length+1) ∧ available V ids x := by
  obtain ⟨W,p,q⟩ := products js a ids
  have m : ∀ t ∈ terms ids js, available W ids t := by
    intro t ht
    simp only [terms,List.mem_cons,List.mem_append,List.mem_map] at ht
    rcases ht with rfl|((⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)|⟨j,hj,rfl⟩)
    · exact ⟨_,p.keep _ u,by funext i; simp [clamp]⟩
    · exact ⟨_,p.keep _ (a j hj).1,rfl⟩
    · exact ⟨_,p.keep _ (a j hj).2,rfl⟩
    · exact q j hj
  obtain ⟨V,b,t⟩ := compute (p.keep _ z) m (express h)
  exact ⟨V,(p.chain b).extend (by simp [terms]; omega),t⟩

end Audit.Sampling
