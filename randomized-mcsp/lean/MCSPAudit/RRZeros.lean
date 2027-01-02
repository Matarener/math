import MCSPAudit.RRSeparate
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}

variable (A : Pointed β R)

/-- Release one zero restriction at a time using independent translates. -/
theorem release {n m : Nat} (le : n ≤ m) (l : List β) (nd : l.Nodup)
    (sepH : Separates A l n) (s : List R) (ds : s.Nodup)
    (sub : ∀ x ∈ s, InL A m x) (zero : ∀ x ∈ s, ∀ i ∈ l, A.ev x i = nilV) :
    ∃ r : List R, r.Nodup ∧ (∀ x ∈ r, InL A m x) ∧ r.length = s.length*512^l.length := by
  induction l generalizing s with
  | nil => exact ⟨s,ds,sub,by simp⟩
  | cons i l ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    obtain ⟨f,p,q,v⟩ := sepH i (by simp)
    let u := fun c => A.times (A.con c) f
    obtain ⟨t,dt,len,mem⟩ := cosets A s ds (fun x => A.ev x i) u (by
      intro x hx c
      unfold u; dsimp only
      rw [A.ev_add,zero x hx i (by simp),A.ev_mul,A.ev_con,q,mul_one,field.sum_comm,field.zero])
    have st : Separates A l n := by
      intro j hj
      obtain ⟨g,a,b,c⟩ := sepH j (by simp [hj])
      exact ⟨g,a,b,fun k hk => c k (by simp [hk])⟩
    obtain ⟨r,dr,sr,lr⟩ := ih d st t dt (by
      intro y hy
      obtain ⟨x,hx,c,rfl⟩ := (mem _).mp hy
      exact plus_bound A (sub _ hx) (scalar A c (f := f) (Nat.le_trans p le))) (by
      intro y hy j hj
      obtain ⟨x,hx,c,rfl⟩ := (mem _).mp hy
      have e : i ≠ j := by intro e; exact ne (e.symm ▸ hj)
      unfold u
      rw [A.ev_add,zero x hx j (by simp [hj]),A.ev_mul,v j (by simp [hj]) e,
        comm,zero_mul,field.zero])
    exact ⟨r,dr,sr,by rw [lr,len,List.length_cons,Nat.pow_succ]; ac_rfl⟩

/-- Every nonzero f in L(aQ) has at most a distinct rational zeros
away from Q. There is no principal-divisor degree hypothesis. -/
theorem zeros {f : R} {a : Nat} (nonzero : f ≠ A.con nilV) (hf : InL A a f)
    {l : List β} (nd : l.Nodup) (van : ∀ i ∈ l, A.ev f i = nilV) :
    l.length ≤ a := by
  obtain ⟨n,h⟩ := finite_sep A l
  obtain ⟨s,u⟩ := enumerate A n
  obtain ⟨t,v⟩ := enumerate A (n+a)
  have dn := map_nd u.1 (A.times f) (fun x y => A.domain f x y nonzero)
  obtain ⟨r,dr,sr,lr⟩ := release A (Nat.le_add_right n a) l nd h _ dn (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    rw [Nat.add_comm]; exact product A hf ((u.2.1 x).mp hx)) (by
    intro y hy i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    rw [A.ev_mul,van i hi,zero_mul])
  have b := Nat.le_trans (fits dr (show r ⊆ t from fun x hx => (v.2.1 x).mpr (sr x hx)))
    (upper A u v)
  rw [lr,List.length_map] at b
  have c := Nat.le_of_mul_le_mul_left b (by rw [u.2.2]; exact Nat.pow_pos (by decide))
  exact Nat.le_of_not_gt (fun e => Nat.not_lt_of_ge c (Nat.pow_lt_pow_right (by decide) e))

end Audit.C8.RR
