import MCSPAudit.Detection
namespace Audit.X7
open Program Packing Spec.Test
abbrev Forms := List Signal
def raw (i : Nat) : Signal := fun x => x i
def blank : Signal := fun _ => false
def plus (f g : Signal) : Signal := fun x => f x ^^ g x
def act (fs : Forms) (x : Bits) := fs.countP (fun f => f x)
def Silent (fs : Forms) (x : Bits) := ∀ f ∈ fs, f x = false
def supported (ids : Row) (x : Bits) := ∀ i, x i = true → i ∈ ids
def Short (ids : Row) (r : Nat) (x : Bits) :=
  supported ids x ∧ active ids x ∧ weight ids x ≤ r
def Far (ids : Row) (r : Nat) (fs : Forms) :=
  ∀ x, Short ids r x → ¬ Silent fs x
structure Moves (ids : Row) (x : Bits) (ms : List Bits) : Prop where
  touch : ∀ d ∈ ms, active ids d
  sep : ∀ i, ms.countP (raw i) ≤ (x i).toNat

def fits (ms : List Bits) (x : Bits) (f : Signal) := Linear f ∧ ms.countP f ≤ (f x).toNat

theorem pair_le (d e : Bits) (ts : List Bits) (f : Signal) (lin : Linear f) :
    (add d e :: ts).countP f ≤ (d::e::ts).countP f := by
  simp only [List.countP_cons,lin d e]
  cases f d <;> cases f e <;> simp <;> omega

theorem act_cons (f : Signal) (fs : Forms) (x : Bits) :
    act (f::fs) x = (f x).toNat + act fs x := by
  unfold act; rw [List.countP_cons]; cases f x <;> simp [Nat.add_comm]

theorem charge {ids x ms} (m : Moves ids x ms) {a b : Signal}
    (la : fits ms x a) (lb : fits ms x b) :
    ∃ ns, Moves ids x ns ∧ (∀ f, fits ms x f → fits ns x f) ∧ fits ns x (plus a b) ∧
      2*ms.length + (plus a b x).toNat ≤ 2*ns.length + (a x).toNat + (b x).toNat := by
  let c := plus a b
  have lin : Linear c := by
    intro d e
    unfold c plus
    rw [la.1 d e,lb.1 d e]
    cases a d <;> cases a e <;> cases b d <;> cases b e <;> decide
  have z : ms.countP c ≤ (a x).toNat + (b x).toNat := by
    refine Nat.le_trans (counting ms _ (fun d => a d || b d) ?_)
      (Nat.le_trans (count_or ms a b) (Nat.add_le_add la.2 lb.2))
    intro d _ h
    unfold c plus at h
    cases p : a d <;> cases q : b d <;> simp [p,q] at *
  by_cases ok : ms.countP c ≤ (c x).toNat
  · refine ⟨ms,m,fun _ h => h,⟨lin,ok⟩,?_⟩
    unfold plus; cases a x <;> cases b x <;> simp <;> omega
  have both : a x = true ∧ b x = true := by
    rw [show c x = (a x ^^ b x) from rfl] at ok
    cases p : a x <;> cases q : b x <;> simp only [p,q] at ok z <;> first | exact ⟨rfl,rfl⟩ | exact False.elim (ok z)
  rw [both.1,both.2] at z
  have t : c x = false := by simp [c,plus,both]
  rw [t] at ok
  have perm := List.filter_append_perm c ms
  let ns := ms.filter (fun u => !c u)
  have clean : ns.countP c = 0 := List.countP_eq_zero.mpr (by
    intro u hu; simpa using (List.mem_filter.mp hu).2)
  have sub : ns.Sublist ms := List.filter_sublist
  have base : Moves ids x ns := ⟨fun _ h => m.touch _ (sub.subset h),
    fun i => Nat.le_trans sub.countP_le (m.sep i)⟩
  have len : (ms.filter c).length + ns.length = ms.length := by
    simpa only [List.length_append] using perm.length_eq
  change ms.countP c ≤ 1+1 at z
  change ¬ ms.countP c ≤ 0 at ok
  rw [List.countP_eq_length_filter] at z ok
  have last : (plus a b x).toNat = 0 := by simp [show plus a b x = false from t]
  rw [last,both.1,both.2]
  cases h : ms.filter c with
  | nil => simp [h] at ok
  | cons d ds =>
    cases ds with
    | nil =>
      refine ⟨ns,base,fun f hf => ⟨hf.1,Nat.le_trans sub.countP_le hf.2⟩,
        ⟨lin,by rw [clean]; omega⟩,?_⟩
      simp [h] at len; simp; omega
    | cons e es =>
      have nil : es = [] := by
        rw [h,List.length_cons,List.length_cons] at z
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst es
      rw [h] at perm
      change (d::e::ns).Perm ms at perm
      have bound (f : Signal) (lf : Linear f) : (add d e::ns).countP f ≤ ms.countP f :=
        Nat.le_trans (pair_le d e ns f lf) (Nat.le_of_eq (perm.countP_eq f))
      have equal : c (add d e) = false := by
        have a1 := (List.mem_filter.mp (show d ∈ ms.filter c by simp [h])).2
        have a2 := (List.mem_filter.mp (show e ∈ ms.filter c by simp [h])).2
        simp [lin d e,a1,a2]
      refine ⟨add d e::ns,⟨?_,fun i => Nat.le_trans (bound (raw i) (fun _ _ => rfl)) (m.sep i)⟩,
        fun f hf => ⟨hf.1,Nat.le_trans (bound f hf.1) hf.2⟩,⟨lin,?_⟩,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl|hh
        · obtain ⟨i,hi,di⟩ := m.touch d (perm.subset List.mem_cons_self)
          have q := m.sep i
          rw [← perm.countP_eq,List.countP_cons,List.countP_cons] at q
          unfold raw at q
          have ei : e i = false := by
            cases eu : e i <;> cases v : x i <;> simp [di,eu,v] at q ⊢
          exact ⟨i,hi,by simp [add,di,ei]⟩
        · exact base.touch _ hh
      · change (add d e::ns).countP c ≤ _
        simp [equal,clean]
      · simp [h] at len; simp; omega
end Audit.X7
