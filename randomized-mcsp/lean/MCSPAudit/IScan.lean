import MCSPAudit.IRank
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

open X7 Spec.Test
abbrev Tap := Prog → Row
variable (tap : Tap)
def width : Prog → Nat
  | [] => 0
  | .bin _::p => width p
  | .ask _::p => (tap p).length + width p

def scan (o : Wire) : Prog → Bits → List Bool
  | [],d => [d o.src]
  | .bin g::p,d =>
    let t := scan o p (lin g d)
    if g.isAnd then d g.left.src :: d g.right.src :: t else t
  | .ask q::p,d => (tap p).map d ++ scan o p (write d q.dst false)

theorem scan_size (o : Wire) (p : Prog) (d : Bits) :
    (scan tap o p d).length = 2*O11.A p+width tap p+1 := by
  induction p generalizing d with
  | nil => rfl
  | cons g p ih =>
    cases g with
    | bin g =>
      have u := ih (lin g d)
      cases h : g.isAnd <;> simp [scan,h,O11.A,ordinary,ands,width] at * <;> omega
    | ask q =>
      rw [scan,List.length_append,List.length_map,ih]
      simp only [O11.A,ordinary,width]; omega

theorem compileScan (ids : Row) (nd : ids.Nodup) (o : Wire) (p : Prog)
    (pool : Signal → Prop) (base : ∀ f, Base ids f → pool f) (valid : ∀ f, pool f → Valid ids f)
    (s : Nat → Signal) (ok : ∀ i, pool (s i))
    (out : Forms) (done : ∀ f ∈ out, pool f) :
    ∃ fs, Can (Heavy ids) pool (X p) fs ∧ (∀ f ∈ fs, Linear f) ∧
      ∀ x, fs.map (fun f => f x) = out.map (fun f => f x) ++ scan tap o p (fun i => s i x) := by
  induction p generalizing pool s out with
  | nil =>
    have e : ∀ f ∈ out ++ [s o.src], pool f := by
      intro f hf
      rcases List.mem_append.mp hf with a|a
      · exact done f a
      · simp at a; subst f; exact ok _
    exact ⟨_,.done e,fun f hf => (valid f (e f hf)).1,by simp [scan]⟩
  | cons g p ih =>
    cases g with
    | ask q =>
      let t : Nat → Signal := fun i => if i = q.dst then blank else s i
      have b : pool blank := base _ (.inl rfl)
      obtain ⟨fs,can,h,e⟩ := ih pool base valid t
        (fun i => by unfold t; split; exact b; exact ok _) (out ++ (tap p).map s)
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
      rw [e,eq,scan,List.map_append,List.append_assoc,List.map_map]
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
        cases z : g.isAnd <;> simp [args,scan,z,a,b]
  

end Audit.IR
