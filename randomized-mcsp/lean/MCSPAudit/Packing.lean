import MCSPAudit.Masks
namespace Audit.Packing
open Program Classical

def copyExt (i j : Nat) (ne : j ≠ i) (r : Rule)
    (ok : r = .eq i j ∨ r = .eq j i) : Extension i r where
  val _ d := d j
  ok := by intro c d; rcases ok with rfl|rfl <;> simp [Rule.ok,write,ne]
  cap := by
    intro xs ys hx hy
    have := hx j
    have := hy j
    rcases ok with rfl|rfl <;> simp only [Rule.pins,List.length_cons,List.length_nil] <;> omega

def gateExt (i a b : Nat) (k : Bool) (ha : a ≠ i) (hb : b ≠ i) :
    Extension i (.bin i a b k) where
  val c d := op c k (d a) (d b)
  ok := by intro c d; simp [Rule.ok,write,ha,hb]
  cap := by
    intro xs ys hx hy
    have low (ms : List Bits) (h : disj ms) :
        ms.countP (fun d => d a && d b) ≤ 1 :=
      Nat.le_trans (counting ms _ (fun d => d a) (fun _ _ e => (Bool.and_eq_true ..).mp e |>.1)) (h a)
    have high (ms : List Bits) (h : disj ms) :
        ms.countP (fun d => d a || d b) ≤ 2 :=
      Nat.le_trans (count_or ..) (Nat.add_le_add (h a) (h b))
    have := low xs hx
    have := low ys hy
    have := high xs hx
    have := high ys hy
    cases k <;> simp [Rule.pins,op] <;> omega

theorem private_rule (i : Nat) (r : Rule) (one : r.pins.count i = 1)
    (a : ¬ r.ok false (unitMask i)) (b : ¬ r.ok true (unitMask i)) :
    Nonempty (Extension i r) := by
  cases r with
  | eq u v =>
    by_cases e : u = i
    · subst u
      have ne : v ≠ i := by intro h; subst v; simp [Rule.pins] at one
      exact ⟨copyExt i v ne _ (Or.inl rfl)⟩
    · have h : v = i := by
        by_cases h : v = i
        · exact h
        · simp [Rule.pins,e,h] at one
      subst v
      exact ⟨copyExt i u e _ (Or.inr rfl)⟩
  | bin z l t k =>
    by_cases e : z = i
    · subst z
      have hl : l ≠ i := by intro h; subst l; simp [Rule.pins,List.count_cons] at one
      have ht : t ≠ i := by intro h; subst t; simp [Rule.pins,List.count_cons] at one
      exact ⟨gateExt i l t k hl ht⟩
    · have hh : (i == z) = false := by simp; exact Ne.symm e
      have aux : ¬ (i == l) = true ∨ ¬ (i == t) = true := by
        by_cases m : i = l
        · subst l
          have n : i ≠ t := by intro eq; subst t; simp [Rule.pins,e] at one
          exact Or.inr (by simp [n])
        · exact Or.inl (by simp [m])
      cases k <;> simp [Rule.ok,unitMask,hh,op] at a b <;> grind

def Packed (v : List Nat) (rs : Rules) : Prop :=
  ∃ xs ys, Pack v rs false xs ∧ Pack v rs true ys ∧
    2*v.length ≤ (pins rs).length + xs.length + ys.length

noncomputable def allowed (rs : Rules) (c : Bool) (i : Nat) :=
  decide (solves c rs (unitMask i))

theorem singles (v : List Nat) (nd : v.Nodup) (rs : Rules) (c : Bool) :
    Pack v rs c ((v.filter (allowed rs c)).map unitMask) := by
  constructor
  · intro i
    rw [List.countP_map]
    exact occ _ (nd.filter _) i
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    exact ⟨i,(List.mem_filter.mp hi).1,by simp [unitMask]⟩

theorem base (v : List Nat) (nd : v.Nodup) (rs : Rules)
    (h : ∀ i ∈ v, (pins rs).count i = 1 →
      solves false rs (unitMask i) ∨ solves true rs (unitMask i)) : Packed v rs := by
  refine ⟨_,_,singles v nd rs false,singles v nd rs true,?_⟩
  rw [List.length_map,List.length_map,← List.countP_eq_length_filter,← List.countP_eq_length_filter]
  have estimate (u : List Nat) (sub : u ⊆ v) :
      2*u.length ≤ (u.map fun i => (pins rs).count i).sum +
        u.countP (allowed rs false) + u.countP (allowed rs true) := by
    induction u with
    | nil => simp
    | cons i us ih =>
      have a := ih (fun _ e => sub (List.mem_cons_of_mem i e))
      rw [List.length_cons,List.map_cons,List.sum_cons,List.countP_cons,List.countP_cons]
      by_cases e : (pins rs).count i = 0
      · have l : allowed rs false i = true := decide_eq_true (absent _ _ _ (List.count_eq_zero.mp e))
        have r : allowed rs true i = true := decide_eq_true (absent _ _ _ (List.count_eq_zero.mp e))
        rw [if_pos l,if_pos r]; omega
      · by_cases w : (pins rs).count i = 1
        · rcases h i (sub List.mem_cons_self) w with l|r
          · rw [if_pos (show allowed rs false i = true from decide_eq_true l)]; omega
          · rw [if_pos (show allowed rs true i = true from decide_eq_true r)]; omega
        · omega
  have := estimate v (by simp)
  have := count_sum v (pins rs) nd
  omega

theorem packing (v : List Nat) (nd : v.Nodup) (rs : Rules) : Packed v rs := by
  suffices aux : ∀ n, ∀ v : List Nat, v.length = n → v.Nodup → ∀ rs, Packed v rs from
    aux _ v rfl nd rs
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v en nd rs
    by_cases h : ∀ i ∈ v, (pins rs).count i = 1 →
        solves false rs (unitMask i) ∨ solves true rs (unitMask i)
    · exact base v nd rs h
    simp only [not_forall,not_or] at h
    obtain ⟨i,hi,one,na,nb⟩ := h
    have fail := na
    unfold solves at fail
    simp only [not_forall] at fail
    obtain ⟨r,hr,no⟩ := fail
    have used : i ∈ r.pins := by
      apply Classical.byContradiction
      intro nh
      exact no (absent false i [r] (by simp [pins,nh]) r List.mem_cons_self)
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hr
    let q := s ++ t
    have perm : (r::q).Perm (s ++ r::t) := List.perm_middle.symm
    have pe : (r.pins ++ pins q).Perm (pins (s ++ r::t)) :=
      (perm.map Rule.pins).flatten
    rw [← (List.perm_iff_count.mp pe i),List.count_append] at one
    have := List.count_pos_iff.mpr used
    have free : i ∉ pins q := List.count_eq_zero.mp (by omega)
    have no' : ¬ r.ok true (unitMask i) := by
      intro a
      apply nb
      intro u hu
      rcases List.mem_cons.mp (perm.mem_iff.mpr hu) with rfl|e
      · exact a
      · exact absent _ _ _ free u e
    obtain ⟨ext⟩ := private_rule i r (by omega) no no'
    have len := List.length_erase_of_mem hi
    have positive := List.length_pos_of_mem hi
    obtain ⟨xs,ys,l,rp,sz⟩ := ih (v.erase i).length (by omega) (v.erase i) rfl (nd.erase i) q
    have cap := ext.cap xs ys l.sep rp.sep
    obtain ⟨us,pu,lu⟩ := extend_pack ext free false l nd
    obtain ⟨ws,pw,lw⟩ := extend_pack ext free true rp nd
    have back {c ms} (a : Pack v (r::q) c ms) : Pack v (s ++ r::t) c ms :=
      ⟨a.sep,fun d hd u hu => a.good d hd u (perm.mem_iff.mpr hu),a.hit⟩
    refine ⟨us,ws,back pu,back pw,?_⟩
    rw [← pe.length_eq,List.length_append]
    omega
end Audit.Packing
