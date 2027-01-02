import MCSPAudit.PairBound
/-! The accounting identity as a list of actual signal functions.
A separate copy occurs for each use beyond the first. -/
namespace Audit.Packing
open Program Repair

abbrev Signal := Bits → Bool
def weighted (v : List Signal) (x y : Bits) := v.countP (fun f => f x ^^ f y)
def unusedBy (j : Nat) (us : List Nat) := us.filter (fun i => !(i == j))
def demand (o : Wire) : List Op → List Nat
  | [] => [o.src]
  | g :: p => g.left.src :: g.right.src :: unusedBy g.dst (demand o p)

theorem read_count (o : Wire) (p : List Op) (i : Nat) :
    (demand o p).count i = consumers o i p := by
  induction p with
  | nil => rw [demand,List.count_cons,consumers]; simp
  | cons g p ih =>
    rw [demand,List.count_cons,List.count_cons,consumers,pinCount]
    by_cases e : g.dst = i
    · have h : (unusedBy g.dst (demand o p)).count i = 0 :=
        List.count_eq_zero.mpr (by simp [unusedBy,e])
      rw [h]
      simp [e]; omega
    · have h : (unusedBy g.dst (demand o p)).count i = (demand o p).count i :=
        List.count_filter (by simp [Ne.symm e])
      rw [h,ih]; simp [e]; omega

theorem dist_cons (j : Nat) (us : List Nat) (x y : Bits) :
    dist (j::us) x y = diff (x j) (y j) + dist us x y := by
  unfold dist diff
  rw [List.countP_cons]
  cases x j ^^ y j <;> simp [Nat.add_comm]

theorem wt_cons (f : Signal) (fs : List Signal) (x y : Bits) :
    weighted (f::fs) x y = diff (f x) (f y) + weighted fs x y := by
  unfold weighted diff
  rw [List.countP_cons]
  cases f x ^^ f y <;> simp [Nat.add_comm]

theorem dist_perm {a b : List Nat} (h : a.Perm b) (x y : Bits) :
    dist a x y = dist b x y := h.countP_eq _

theorem split_write (g : Op) (us : List Nat) :
    ∃ fs : List Signal, (unusedBy g.dst us).length + fs.length = us.length ∧
      ∀ x y, dist us (step g x) (step g y) =
        dist (unusedBy g.dst us) x y + weighted fs x y := by
  induction us with
  | nil => exact ⟨[],rfl,fun _ _ => rfl⟩
  | cons j us ih =>
    obtain ⟨fs,h,e⟩ := ih
    have eq (u : Bits) : step g u = write u g.dst (out g u) := rfl
    by_cases hj : j = g.dst
    · have t : unusedBy g.dst (j::us) = unusedBy g.dst us := by simp [unusedBy,hj]
      refine ⟨out g :: fs,by rw [t,List.length_cons,List.length_cons]; omega,?_⟩
      intro x y
      rw [dist_cons,e,t,wt_cons]
      have k (u : Bits) : step g u j = out g u := by simp [eq,write,hj]
      rw [k,k]; omega
    · have t : unusedBy g.dst (j::us) = j :: unusedBy g.dst us := by simp [unusedBy,hj]
      refine ⟨fs,by rw [t,List.length_cons,List.length_cons]; omega,?_⟩
      intro x y
      rw [dist_cons,e,t,dist_cons]
      have k (u : Bits) : step g u j = u j := by simp [eq,write,hj]
      rw [k,k]; omega

theorem step_identity (g : Op) (us : List Nat) (mem : g.dst ∈ us) :
    ∃ fs : List Signal, (unusedBy g.dst us).length + fs.length + 1 = us.length ∧
      ∀ x y, dist us (step g x) (step g y) =
        diff (out g x) (out g y) + dist (unusedBy g.dst us) x y + weighted fs x y := by
  obtain ⟨fs,l,h⟩ := split_write g (us.erase g.dst)
  have pp := List.perm_cons_erase mem
  have ep : (unusedBy g.dst us).Perm (unusedBy g.dst (us.erase g.dst)) := by
    simpa [unusedBy] using pp.filter (fun i => !(i == g.dst))
  refine ⟨fs,by rw [ep.length_eq,l]; exact pp.length_eq.symm,?_⟩
  intro x y
  have k (u : Bits) : step g u g.dst = out g u := by
    change write u g.dst (out g u) g.dst = _; simp [write]
  rw [dist_perm pp,dist_cons,k,k,h,dist_perm ep,Nat.add_assoc]

theorem account (o : Wire) (p : List Op) (live : Live o p) :
    ∃ fs : List Signal, (demand o p).length + fs.length = p.length + 1 ∧
      ∀ x y, incidence p x y + diff (run o p x) (run o p y) =
        changes p x y + dist (demand o p) x y + weighted fs x y := by
  induction p with
  | nil =>
    refine ⟨[],rfl,?_⟩
    intro x y
    have aux : ∀ a b s : Bool, diff (a ^^ s) (b ^^ s) = diff a b := by decide
    simp [run,Wire.read,aux,incidence,changes,demand,dist,weighted]
    cases x o.src <;> cases y o.src <;> decide
  | cons g p ih =>
    obtain ⟨fs,l,h⟩ := ih live.2
    have mem := List.count_pos_iff.mp (show 0 < (demand o p).count g.dst by
      rw [read_count]; exact live.1)
    obtain ⟨es,n,a⟩ := step_identity g _ mem
    refine ⟨es ++ fs.map (fun f => f ∘ step g),?_,?_⟩
    · simp only [demand,List.length_cons,List.length_append,List.length_map]; omega
    · intro x y
      have q := h (step g x) (step g y)
      rw [a] at q
      have e : weighted (es ++ fs.map (fun f => f ∘ step g)) x y =
          weighted es x y + weighted fs (step g x) (step g y) := by
        simp [weighted,Function.comp_def]
      rw [e,incidence,run,run,changes,demand,dist_cons,dist_cons,costIn]
      omega

theorem reserve (ids us : List Nat) (nd : ids.Nodup) (sub : ids ⊆ us) :
    ∃ rest, us.Perm (ids ++ rest) := by
  induction ids generalizing us with
  | nil => exact ⟨us,.refl _⟩
  | cons i ids ih =>
    obtain ⟨h,nd⟩ := List.nodup_cons.mp nd
    have pp := List.perm_cons_erase (sub List.mem_cons_self)
    have su : ids ⊆ us.erase i := by
      intro j hj
      have a := pp.mem_iff.mp (sub (List.mem_cons_of_mem _ hj))
      rcases List.mem_cons.mp a with rfl|a
      · contradiction
      · exact a
    obtain ⟨t,q⟩ := ih _ nd su
    exact ⟨t,pp.trans (q.cons i)⟩

theorem wires (o : Wire) (p : List Op) (live : Live o p) (ids : List Nat)
    (nd : ids.Nodup) (used : ∀ i ∈ ids, 0 < consumers o i p) :
    ∃ fs : List Signal, ids.length + fs.length = p.length + 1 ∧
      ∀ x y, incidence p x y + diff (run o p x) (run o p y) =
        changes p x y + dist ids x y + weighted fs x y := by
  obtain ⟨fs,l,h⟩ := account o p live
  obtain ⟨r,pr⟩ := reserve ids (demand o p) nd (by
    intro i hi; apply List.count_pos_iff.mp; rw [read_count]; exact used i hi)
  have len := pr.length_eq
  rw [List.length_append] at len
  refine ⟨r.map (fun i (x : Bits) => x i) ++ fs,?_,?_⟩
  · rw [List.length_append,List.length_map]; omega
  · intro x y
    have a : dist (ids ++ r) x y = dist ids x y + dist r x y := List.countP_append
    have b : weighted (r.map (fun i (x : Bits) => x i) ++ fs) x y =
        dist r x y + weighted fs x y := by simp [weighted,dist,Function.comp_def]
    rw [h,dist_perm pr,a,b]; omega
end Audit.Packing
