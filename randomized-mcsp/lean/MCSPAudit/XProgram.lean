import MCSPAudit.XMean
namespace Audit.X7
open Program Packing Spec.Test

def Valid (ids : Row) (f : Signal) := Linear f ∧ Local ids f
theorem extend_valid {ids a b} (u : Valid ids a) (v : Valid ids b) : Valid ids (plus a b) := by
  constructor
  · intro x y
    unfold plus
    rw [u.1 x y,v.1 x y]
    cases a x <;> cases a y <;> cases b x <;> cases b y <;> decide
  · intro x; unfold plus; rw [u.2,v.2]

theorem compile (ids : Row) (nd : ids.Nodup) (o : Wire) (p : List Op)
    (pool : Signal → Prop) (base : ∀ f, Base ids f → pool f) (valid : ∀ f, pool f → Valid ids f)
    (s : Nat → Signal) (ok : ∀ i, pool (s i))
    (out : Forms) (done : ∀ f ∈ out, pool f) :
    ∃ fs, Can (Heavy ids) pool (xors p) fs ∧ (∀ f ∈ fs, Linear f) ∧
      ∀ x, fs.map (fun f => f x) = out.map (fun f => f x) ++ ports o p (fun i => s i x) := by
  induction p generalizing pool s out with
  | nil =>
    have e : ∀ f ∈ out ++ [s o.src], pool f := by
      intro f hf
      rcases List.mem_append.mp hf with a|a
      · exact done f a
      · simp at a; subst f; exact ok _
    exact ⟨_,.done e,fun f hf => (valid f (e f hf)).1,by simp [ports]⟩
  | cons g p ih =>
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
    · have weaken (h : pool c) : Can (Heavy ids) pool (xors p) fs := by
        have eq : ext = pool := by
          funext f; apply propext
          exact ⟨fun q => q.elim id (fun z => z.symm ▸ h),Or.inl⟩
        rwa [eq] at can
      cases z : g.isAnd with
      | true =>
        have y : xors (g::p) = xors p := by simp [xors,z]
        rw [y]
        exact weaken (base _ (.inl (by simp [c,z])))
      | false =>
        have y : xors (g::p) = xors p+1 := by simp [xors,z]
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
      cases z : g.isAnd <;> simp [args,ports,z,a,b]

theorem realize (ids : Row) (nd : ids.Nodup) (o : Wire) (p : List Op) (r : Nat)
    (witness : ∀ d, Short ids r d → ∃ x, run o p (add x d) ≠ run o p x) :
    ∃ fs, Can (Heavy ids) (Base ids) (xors p) fs ∧ (∀ f ∈ fs, Linear f) ∧
      fs.length = 2*ands p+1 ∧ Far ids r fs := by
  let s : Nat → Signal := fun i => if i ∈ ids then raw i else blank
  obtain ⟨fs,h,l,e⟩ := compile ids nd o p (Base ids) (fun _ h => h) (fun _ h => base_linear h)
    s (by intro i; unfold s; split
          · exact .inr ⟨i,by assumption,rfl⟩
          · exact .inl rfl)
    [] (by simp)
  refine ⟨fs,h,l,?_,?_⟩
  · have q := congrArg List.length (e zero)
    simpa only [List.length_map,List.map_nil,List.nil_append,(costs o p _).1] using q
  · intro d hd z
    apply distance o p _ witness d hd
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
end Audit.X7
