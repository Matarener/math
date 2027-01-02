import MCSPAudit.XBuild
namespace Audit.X7
open Packing Program Spec.Test
open Spec (sm mass sign)

def sample : Row → List Bits
  | [] => [zero]
  | i::t =>
    let a := sample t
    let b := a.map (fun x => add x (unitMask i))
    a ++ b ++ b ++ b

def H (t : Row) := mass (sample t)
def avg (t : Row) (f : Signal) := sm (sample t) (fun x => sign (f x))

theorem scale (i : Nat) (t : Row) : H (i::t) = 4*H t := by
  unfold H mass; rw [sample]; simp only [List.length_append,List.length_map]; omega

theorem positive (t : Row) : 0 < H t := by
  induction t with
  | nil => decide
  | cons i t ih => rw [scale]; omega

theorem sample_closed (t : Row) (x : Bits) (hx : x ∈ sample t) : supported t x := by
  induction t generalizing x with
  | nil => simp [sample] at hx; subst x; simp [supported,zero]
  | cons i t ih =>
    have move (y : Bits) (hy : y ∈ sample t) : supported (i::t) (add y (unitMask i)) := by
      intro j hj
      by_cases e : i = j
      · simp [e]
      · have b : (i == j) = false := beq_eq_false_iff_ne.mpr e
        exact List.mem_cons_of_mem _ (ih y hy j (by simpa [add,unitMask,b] using hj))
    simp only [sample,List.mem_append,List.mem_map] at hx
    rcases hx with ((h|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩
    · exact fun j e => List.mem_cons_of_mem _ (ih _ h j e)
    all_goals exact move y hy

theorem recurrence (f : Signal) (hf : Linear f) (i : Nat) (t : Row) :
    avg (i::t) f = if f (unitMask i) then -2*avg t f else 4*avg t f := by
  have e (x : Bits) : sign (f (add x (unitMask i))) = sign (f (unitMask i))*sign (f x) := by
    rw [hf]; cases f x <;> cases f (unitMask i) <;> decide
  unfold avg
  rw [sample]
  simp only [Spec.sapp,Spec.smap,e,Spec.sl]
  unfold sign; split <;> grind

def Base (ids : Row) (f : Signal) := f = blank ∨ ∃ i ∈ ids, f = raw i
def Heavy (ids : Row) (f : Signal) := -H ids ≤ 8*avg ids f
def Local (ids : Row) (f : Signal) := ∀ x, f (restrictTo ids x) = f x

theorem classification (ids : Row) (nd : ids.Nodup) (f : Signal) (lin : Linear f) :
    (avg ids f = H ids ∧ (fun x => f (restrictTo ids x)) = blank) ∨
    (2*avg ids f = -H ids ∧ ∃ i ∈ ids, (fun x => f (restrictTo ids x)) = raw i) ∨
    (-H ids ≤ 8*avg ids f ∧ 4*avg ids f ≤ H ids) := by
  induction ids with
  | nil =>
    have z : f zero = false := by
      have h := lin zero zero
      rw [show add zero zero = zero by funext i; simp [add,zero]] at h
      simpa using h
    left
    have e (x) : restrictTo [] x = zero := by funext j; simp [restrictTo,one,zero]
    simp [e,z,H,mass,sample,avg,sm,sign]; rfl
  | cons i t ih =>
    obtain ⟨ne,nt⟩ := List.nodup_cons.mp nd
    have r (x : Bits) : restrictTo (i::t) x =
        add (restrictTo t x) (times (x i) (unitMask i)) := by
      funext j
      by_cases b : j = i
      · simp [b,restrictTo,one,ne,add,times,unitMask]
      · simp [restrictTo,one,b,add,times,unitMask,beq_eq_false_iff_ne.mpr (Ne.symm b)]
    have e (x) : f (restrictTo (i::t) x) =
        (f (restrictTo t x) ^^ (x i && f (unitMask i))) := by rw [r,lin,scalar lin]
    rw [recurrence f lin,scale]
    have := positive t
    rcases ih nt with ⟨q,z⟩|⟨q,j,hj,u⟩|⟨q,v⟩
    · cases b : f (unitMask i)
      · exact .inl ⟨by simp; omega,funext (fun x => by
          have h := congrFun z x; simp only at h; simp [e,h,b])⟩
      · exact .inr (.inl ⟨by simp; omega,i,List.mem_cons_self,funext (fun x => by
          have h := congrFun z x; simp only at h; simp [e,h,b,blank,raw])⟩)
    · cases b : f (unitMask i)
      · exact .inr (.inl ⟨by simp; omega,j,List.mem_cons_of_mem _ hj,funext (fun x => by
          have h := congrFun u x; simp only at h; simp [e,h,b])⟩)
      · exact .inr (.inr (by simp; omega))
    · right; right; split <;> omega
end Audit.X7
