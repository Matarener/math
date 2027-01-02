import MCSPAudit.Superpose
namespace Audit.Packing
open Classical Program Repair

theorem total_weight (v : List Nat) (ms : List Bits) (h : disj ms) :
    (ms.map (weight v)).sum ≤ v.length := by
  unfold weight
  rw [exchange ms v (fun d i => d i)]
  induction v with
  | nil => simp
  | cons i v ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons]
    have := h i
    omega

theorem discard (v : List Nat) (ms : List Bits) (h : disj ms) (R : Nat) :
    ∃ ys : List Bits, ys.Sublist ms ∧ ms.length ≤ ys.length + v.length/(R+1) ∧
      ∀ d ∈ ys, weight v d ≤ R := by
  let f := fun d => decide (weight v d ≤ R)
  let lost := ms.filter (fun d => !f d)
  let keep := ms.filter f
  have cost : lost.length*(R+1) ≤ v.length := by
    have paid (us : List Bits) (sub : us ⊆ lost) :
        us.length*(R+1) ≤ (us.map (weight v)).sum := by
      induction us with
      | nil => simp
      | cons d us ih =>
        have low := ih (fun _ e => sub (List.mem_cons_of_mem _ e))
        have hd := (List.mem_filter.mp (sub List.mem_cons_self)).2
        simp [f] at hd
        rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
        omega
    exact Nat.le_trans (paid lost (by simp))
      (total_weight _ _ (fun i => Nat.le_trans List.filter_sublist.countP_le (h i)))
  have n : keep.length + lost.length = ms.length := by
    simpa only [List.length_append] using (List.filter_append_perm f ms).length_eq
  have := (Nat.le_div_iff_mul_le (by omega)).mpr cost
  exact ⟨keep,List.filter_sublist,by omega,fun d hd =>
    of_decide_eq_true (List.mem_filter.mp hd).2⟩

theorem shorten (v P : List Nat) (ms : List Bits) (h : disj ms) (R : Nat) :
    ∃ ys : List Bits, ys.Sublist ms ∧ ms.length ≤ ys.length + P.length + v.length/(R+1) ∧
      ∀ d ∈ ys, light v P R d := by
  obtain ⟨t,st,nt,a⟩ := discard v ms h R
  obtain ⟨u,su,nu,b⟩ := discard P t (fun i => Nat.le_trans st.countP_le (h i)) 0
  simp at nu
  refine ⟨u,su.trans st,by omega,fun d hd => ⟨a _ (su.subset hd),?_⟩⟩
  have e : P.countP d = 0 := Nat.eq_zero_of_le_zero (b _ hd)
  exact fun i hi => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp e i hi)

theorem ratio_square {k j e : Nat} (h : Ratio k j e) : (k-j)*(k-j) ≤ j*e := by
  by_cases zero : j = 0
  · subst j
    by_cases z : k = 0
    · simp [z]
    · have a := h (e+1) 1
      have b := Nat.mul_le_mul_left (2*(e+1)) (show 1 ≤ k by omega)
      simp at a b
      omega
  · by_cases l : j ≤ k
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
      have u := h d j
      rw [Nat.add_sub_cancel_left]
      apply Nat.le_of_mul_le_mul_left _ (show 0 < j by omega)
      grind
    · rw [Nat.sub_eq_zero_of_le (by omega)]; simp

/-- Any s with 2 S b < (s+1)^2 works. In particular one may round down. -/
theorem corner_bound (x y : Bits) (ids P : List Nat) (A : List Bits)
    (R b S s : Nat) (acc : Bits → Prop) (rs : Rules) (c : Bool) (ms : List Bits)
    (dom : ∀ i, x i ≠ y i → i ∈ ids)
    (pack : Pack (changed ids x y) rs c ms) (n : rs.length ≤ S)
    (member : mix c zero id x y ∈ A) (loc : ShortLocal A ids P R acc)
    (force : ∀ d, solves c rs d → acc (mix c d id x y))
    (cap : A.length < 2^(b+1)) (sq : 2*S*b < (s+1)*(s+1)) :
    ms.length ≤ ids.length/(R+1) + P.length + b + s := by
  obtain ⟨t,st,len,light0⟩ := shorten ids P ms pack.sep R
  have pt := pack.sub st
  obtain ⟨u,sub,du,cu,rate⟩ := greedy rs t pt.sep
  have p : Pack (changed ids x y) rs c u :=
    ⟨du,fun d hd => pt.good d (sub hd),fun d hd => pt.hit d (sub hd)⟩
  have lo := dictionary x y ids R acc c rs u dom force p cu A P loc
    (fun d hd => light0 d (sub hd)) zero (fun r _ => neutral c r) (by
      intro r _ e; cases r <;> simp [Rule.touch,zero] at e) member
  have ub : u.length ≤ b := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_le_of_lt lo cap))
  have h := ratio_square rate
  have le := Nat.mul_le_mul ub (Nat.le_trans (budget rs t pt.sep) (Nat.mul_le_mul_left 2 n))
  rw [Nat.mul_comm b] at le
  have lt := Nat.lt_of_le_of_lt (Nat.le_trans h le) sq
  have := Nat.lt_of_not_ge (fun e : s+1 ≤ t.length-u.length =>
    (Nat.not_le_of_lt lt) (Nat.mul_self_le_mul_self e))
  omega

def K (N P R b s : Nat) := 2*(N/(R+1)+P+b+s)

theorem pair_bound (o : Wire) (p : List Op) (x y : Bits) (ids P : List Nat) (A : List Bits)
    (R b s : Nat) (nd : ids.Nodup) (dom : ∀ i, x i ≠ y i → i ∈ ids)
    (hx : x ∈ A) (hy : y ∈ A) (ax : run o p x = true) (ay : run o p y = true)
    (loc : ShortLocal A ids P R (fun z => run o p z = true))
    (cap : A.length < 2^(b+1)) (sq : 2*p.length*b < (s+1)*(s+1)) :
    2*dist ids x y + changes p x y + L p x y ≤
      incidence p x y + K ids.length P.length R b s := by
  obtain ⟨rs,xs,ys,m⟩ := pack_pair o p x y ids nd dom (ay.trans ax.symm)
  have bound (c : Bool) (us : List Bits) (pk : Pack (changed ids x y) rs c us) :
      us.length ≤ ids.length/(R+1) + P.length + b + s := by
    apply corner_bound x y ids P A R b p.length s (fun z => run o p z = true)
      rs c us dom pk m.count _ loc (fun d hd => (m.project c d hd).trans ax) cap sq
    cases c
    · exact hx
    · exact hy
  have := bound _ _ m.left
  have := bound _ _ m.right
  have := m.budget
  unfold K; omega
end Audit.Packing
