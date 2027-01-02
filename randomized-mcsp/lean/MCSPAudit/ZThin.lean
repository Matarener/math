import MCSPAudit.ZZero
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical
open X7 Spec.Test
theorem compileThin (tap : Tap) (ids : Row) (nd : ids.Nodup) (o : Wire) (p : Prog)
    (pool : Signal → Prop) (base : ∀ f, Base ids f → pool f) (valid : ∀ f, pool f → Valid ids f)
    (s : Nat → Signal) (ok : ∀ i, pool (s i))
    (k : Bits) (mark : Marked k s)
    (out : Forms) (done : ∀ f ∈ out, pool f) :
    ∃ fs, Can (Heavy ids) pool (keepX p k) fs ∧ (∀ f ∈ fs, Linear f) ∧
      ∀ x, fs.map (fun f => f x) = out.map (fun f => f x) ++ compact tap o p k (fun i => s i x) := by
  induction p generalizing pool s out k with
  | nil =>
    have e : ∀ f ∈ out ++ (retain k [o.src]).map s, pool f := by
      intro f hf
      rcases List.mem_append.mp hf with a|a
      · exact done f a
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp a; exact ok _
    exact ⟨_,.done e,fun f hf => (valid f (e f hf)).1,by simp [compact,List.map_map]⟩
  | cons g p ih =>
    cases g with
    | ask q =>
      let t : Nat → Signal := fun i => if i = q.dst then blank else s i
      have b : pool blank := base _ (.inl rfl)
      obtain ⟨fs,can,h,e⟩ := ih pool base valid t
        (fun i => by unfold t; split; exact b; exact ok _) (updateK k (.ask q))
        (next_mark mark (.ask q) blank (fun _ => rfl)) (out ++ (retain k (tap p)).map s)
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
      rw [compact,dif,outs,e,eq,List.map_append,List.append_assoc,List.map_map]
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
      let args := (retain k (outs tap (.bin g) p)).map s
      obtain ⟨fs,can,lf,e⟩ := ih ext vb ve t (by
        intro i; unfold t; split; exact .inr rfl; exact .inl (ok i))
        (updateK k (.bin g)) (next_mark mark (.bin g) c (by simp [updateK,Inst.dst,write]))
        (out++args) (by
          intro f hf
          left
          rcases List.mem_append.mp hf with u|u
          · exact done f u
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp u; exact ok _)
      refine ⟨fs,?_,lf,?_⟩
      · have weaken (h : pool c) : Can (Heavy ids) pool (keepX p (updateK k (.bin g))) fs := by
          have eq : ext = pool := by
            funext f; apply propext
            exact ⟨fun q => q.elim id (fun z => z.symm ▸ h),Or.inl⟩
          rwa [eq] at can
        cases z : g.isAnd with
        | true =>
          have eq : keepX (.bin g::p) k = keepX p (updateK k (.bin g)) := by
            simp [keepX,chargeG,z]
          rw [eq]
          exact weaken (base _ (.inl (by simp [c,z])))
        | false =>
          by_cases m : flagged k g = true
          · have eq : keepX (.bin g::p) k = keepX p (updateK k (.bin g)) := by
              simp [keepX,chargeG,z,m]
            rw [eq]
            apply weaken
            rcases Bool.or_eq_true_iff.mp m with h|h
            · have hb : c = b := by funext x; simp [c,z,a,mark _ h,plus,blank]
              rw [hb]; exact ok _
            · have ha : c = a := by funext x; simp [c,z,b,mark _ h,plus,blank]
              rw [ha]; exact ok _
          have y : keepX (.bin g::p) k = keepX p (updateK k (.bin g))+1 := by
            simp [keepX,chargeG,z,m,Nat.add_comm]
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
        rw [compact,dif,e,state,List.map_append,List.append_assoc]
        simp [args,List.map_map]
  


end Audit.Comp
