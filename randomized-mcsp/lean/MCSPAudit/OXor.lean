import MCSPAudit.OBasic
namespace Audit.O11
open Program Cut Packing Repair

open X7 Spec.Test

def exposed (o : Wire) : Prog → Bits → List Bool
  | [],d => [d o.src]
  | .bin g::p,d =>
    let t := exposed o p (lin g d)
    if g.isAnd then d g.left.src :: d g.right.src :: t else t
  | .ask q::p,d => q.args.map d ++ exposed o p (write d q.dst false)

theorem exposed_size (o : Wire) (p : Prog) (d : Bits) :
    (exposed o p d).length = 2*A p+arity p+1 := by
  induction p generalizing d with
  | nil => rfl
  | cons g p ih =>
    cases g with
    | bin g =>
      have u := ih (lin g d)
      cases h : g.isAnd <;> simp [exposed,h,A,ordinary,ands,arity] at * <;> omega
    | ask q =>
      rw [exposed,List.length_append,List.length_map,ih]
      simp only [A,ordinary,arity]; omega

theorem unchanged (o : Wire) (p : Prog) (d : Bits)
    (h : ∀ b ∈ exposed o p d, b = false) (x : Bits) :
    eval o p (add x d) = eval o p x := by
  induction p generalizing x d with
  | nil =>
    have e := h (d o.src) (by simp [exposed])
    simp [eval,Wire.read,add,e]
  | cons g p ih =>
    cases g with
    | bin g =>
      have a : g.isAnd = true → d g.left.src = false ∧ d g.right.src = false :=
        fun e => ⟨h _ (by simp [exposed,e]),h _ (by simp [exposed,e])⟩
      change eval o p (step g (add x d)) = eval o p (step g x)
      rw [step_diff _ _ _ a]
      exact ih _ (fun b hb => h b (by cases e : g.isAnd <;> simp [exposed,e,hb])) _
    | ask q =>
      have a : q.args.map (add x d) = q.args.map x := List.map_congr_left (by
        intro i hi
        have t : d i = false := h _ (List.mem_append.mpr (.inl (List.mem_map_of_mem hi)))
        simp [add,t])
      have e : tick (.ask q) (add x d) = add (tick (.ask q) x) (write d q.dst false) := by
        funext i
        by_cases hi : i = q.dst <;> simp only [tick,Inst.dst,write,val,a,add,hi] <;> simp
      rw [eval,eval,e]
      exact ih _ (fun b hb => h b (List.mem_append.mpr (.inr hb))) _

theorem compile11 (ids : Row) (nd : ids.Nodup) (o : Wire) (p : Prog)
    (pool : Signal → Prop) (base : ∀ f, Base ids f → pool f) (valid : ∀ f, pool f → Valid ids f)
    (s : Nat → Signal) (ok : ∀ i, pool (s i))
    (out : Forms) (done : ∀ f ∈ out, pool f) :
    ∃ fs, Can (Heavy ids) pool (X p) fs ∧ (∀ f ∈ fs, Linear f) ∧
      ∀ x, fs.map (fun f => f x) = out.map (fun f => f x) ++ exposed o p (fun i => s i x) := by
  induction p generalizing pool s out with
  | nil =>
    have e : ∀ f ∈ out ++ [s o.src], pool f := by
      intro f hf
      rcases List.mem_append.mp hf with a|a
      · exact done f a
      · simp at a; subst f; exact ok _
    exact ⟨_,.done e,fun f hf => (valid f (e f hf)).1,by simp [exposed]⟩
  | cons g p ih =>
    cases g with
    | ask q =>
      let t : Nat → Signal := fun i => if i = q.dst then blank else s i
      have b : pool blank := base _ (.inl rfl)
      obtain ⟨fs,can,h,e⟩ := ih pool base valid t
        (fun i => by unfold t; split; exact b; exact ok _) (out ++ q.args.map s)
        (by
          intro f hf
          rcases List.mem_append.mp hf with a|a
          · exact done f a
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp a
          exact ok _)
      refine ⟨fs,can,h,?_⟩
      intro x
      have eq : (fun i => t i x) = write (fun i => s i x) q.dst false := by
        funext i; by_cases a : i = q.dst <;> simp [t,blank,write,a]
      rw [e,eq,exposed,List.map_append,List.append_assoc,List.map_map]
      rfl
    | bin g =>
      let a := s g.left.src
      let b := s g.right.src
      let c := if g.isAnd then blank else plus a b
      let t : Nat → Signal := fun i => if i = g.dst then c else s i
      have state (x : Bits) : (fun i => t i x) = lin g (fun i => s i x) := by
        funext i
        by_cases e : i = g.dst <;> cases h : g.isAnd <;> simp [t,c,plus,blank,lin,write,e,h,a,b]
      have va : Valid ids c := by
        unfold c; split
        · exact base_linear (.inl rfl)
        · exact extend_valid (valid _ (ok _)) (valid _ (ok _))
      let ext : Signal → Prop := fun f => pool f ∨ f = c
      have vb (f) (h : Base ids f) : ext f := .inl (base f h)
      have ve (f) (h : ext f) : Valid ids f := h.elim (valid f) (fun e => e.symm ▸ va)
      let args := if g.isAnd then [a,b] else []
      obtain ⟨fs,can,lf,e⟩ := ih ext vb ve t (by
        intro i; unfold t; split; exact .inr rfl; exact .inl (ok i))
        (out++args) (by
          intro f hf
          left
          rcases List.mem_append.mp hf with u|u
          · exact done f u
          unfold args at u
          split at u
          · simp at u; rcases u with rfl|rfl <;> apply ok
          · contradiction)
      refine ⟨fs,?_,lf,?_⟩
      · have weaken (h : pool c) : Can (Heavy ids) pool (X p) fs := by
          have eq : ext = pool := by
            funext f; apply propext
            exact ⟨fun q => q.elim id (fun z => z.symm ▸ h),Or.inl⟩
          rwa [eq] at can
        cases z : g.isAnd with
        | true =>
          have y : X (.bin g::p) = X p := by simp [X,ordinary,xors,z]
          rw [y]
          exact weaken (base _ (.inl (by simp [c,z])))
        | false =>
          have y : X (.bin g::p) = X p+1 := by simp [X,ordinary,xors,z]
          rw [y]
          by_cases k : Base ids c
          · exact .skip (weaken (base c k))
          have u : Heavy ids c := by
            have eq : (fun x => c (restrictTo ids x)) = c := funext va.2
            rcases classification ids nd c va.1 with ⟨_,m⟩|⟨_,i,hi,m⟩|⟨m,_⟩
            · exact False.elim (k (.inl (eq.symm.trans m)))
            · exact False.elim (k (.inr ⟨i,hi,eq.symm.trans m⟩))
            · exact m
          have eq : c = plus a b := by simp [c,z]
          unfold ext at can
          rw [eq] at can u
          exact .gate (ok _) (ok _) u can
      · intro x
        rw [e,state]
        cases z : g.isAnd <;> simp [args,exposed,z,a,b]
  
theorem realize11 (ids : Row) (nd : ids.Nodup) (o : Wire) (p : Prog) (r : Nat)
    (witness : ∀ d, Short ids r d → ∃ x, eval o p (add x d) ≠ eval o p x) :
    ∃ fs, Can (Heavy ids) (Base ids) (X p) fs ∧ (∀ f ∈ fs, Linear f) ∧
      fs.length = 2*A p+arity p+1 ∧ Far ids r fs := by
  let s : Nat → Signal := fun i => if i ∈ ids then raw i else blank
  obtain ⟨fs,h,l,e⟩ := compile11 ids nd o p (Base ids) (fun _ h => h) (fun _ h => base_linear h)
    s (by intro i; unfold s; split
          · exact .inr ⟨i,by assumption,rfl⟩
          · exact .inl rfl)
    [] (by simp)
  refine ⟨fs,h,l,?_,?_⟩
  · have q := congrArg List.length (e zero)
    simpa only [List.length_map,List.map_nil,List.nil_append,exposed_size o p _] using q
  · intro d hd z
    have per : ∀ b ∈ exposed o p d, b = false := by
      have u : (fun i => s i d) = d := by
        funext i
        unfold s
        split
        · rfl
        next hi => exact (Bool.eq_false_iff.mpr (fun v => hi (hd.1 i v))).symm
      have a := e d
      rw [u,List.map_nil,List.nil_append] at a
      intro b hb
      rw [← a] at hb
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
      exact z f hf
    obtain ⟨x,b⟩ := witness d hd
    exact b (unchanged o p d per x)

theorem xor_bound {ids : Row} {r F j : Nat} (o : Wire) (p : Prog)
    (nd : ids.Nodup)
    (witness : ∀ d, Short ids r d → ∃ x, eval o p (add x d) ≠ eval o p x)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < F^j) (pos : 1 ≤ F) :
    Bound ids.length (X p) (2*A p+arity p+1) r F := by
  obtain ⟨fs,h,l,e,far⟩ := realize11 ids nd o p r witness
  rw [← e]
  exact xor_lemma nd h l far hr le big pos

end Audit.O11
