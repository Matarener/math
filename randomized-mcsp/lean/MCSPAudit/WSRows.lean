import MCSPAudit.WSCount
namespace Audit.C8.WS
open RR Inner F512 Classical
variable {β R : Type}

def len (w : Nat → Nat) (a d r : Nat) := (a+d-w r)/d
def row (w : Nat → Nat) (a d r : Nat) :=
  (List.range (len w a d r)).map (fun k => w r + d*k)

def rows (w : Nat → Nat) (a d : Nat) : Nat → List Nat
  | 0 => []
  | r+1 => rows w a d r ++ row w a d r

def total (w : Nat → Nat) (a d : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => total w a d r + len w a d r

theorem rows_length (w a d n) : (rows w a d n).length = total w a d n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rows,total,List.length_append,row,List.length_map,List.length_range,ih]

theorem rows_mem {w a d n x} (p : 0 < d) :
    x ∈ rows w a d n ↔ x ≤ a ∧ ∃ r, r < n ∧ ∃ k, x = w r + d*k := by
  have eq (r x : Nat) : x ∈ row w a d r ↔ x ≤ a ∧ ∃ k, x = w r + d*k := by
    rw [row,List.mem_map]
    have key (k : Nat) : k ∈ List.range (len w a d r) ↔ w r + d*k ≤ a := by
      rw [List.mem_range,len,show k < (a+d-w r)/d ↔ k+1 ≤ (a+d-w r)/d from Iff.rfl,
        Nat.le_div_iff_mul_le p,Nat.mul_comm (k+1),Nat.mul_succ]
      omega
    constructor
    · rintro ⟨k,t,rfl⟩; exact ⟨(key k).mp t,k,rfl⟩
    · rintro ⟨t,k,rfl⟩; exact ⟨k,(key k).mpr t,rfl⟩
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows,List.mem_append]
    simp only [ih,eq]
    constructor
    · rintro (⟨t,r,h,b⟩|⟨t,b⟩)
      · exact ⟨t,r,by omega,b⟩
      · exact ⟨t,n,by omega,b⟩
    · rintro ⟨t,r,h,b⟩
      by_cases e : r = n
      · subst r; exact .inr ⟨t,b⟩
      · exact .inl ⟨t,r,by omega,b⟩

theorem rows_nd {w : Nat → Nat} {a d n : Nat} (p : 0 < d)
    (sep : ∀ r s k j : Nat, r < s → s < n → w r + d*k ≠ w s + d*j) :
    (rows w a d n).Nodup := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows,List.nodup_append]
    refine ⟨ih (fun r s k j u v => sep r s k j u (by omega)),?_,?_⟩
    · exact map_nd List.nodup_range _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left p (Nat.add_left_cancel e))
    · intro x hx y hy
      obtain ⟨_,r,h,k,rfl⟩ := (rows_mem p).mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact sep r n k j h (by omega)

end Audit.C8.WS
