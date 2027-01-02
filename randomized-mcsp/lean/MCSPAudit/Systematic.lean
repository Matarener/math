import MCSPAudit.CodeBasic
namespace Audit.C8
open Classical
variable {β : Type}

def Dim (C : Vec β → Prop) (n : Nat) :=
  ∃ ws : List (Vec β), ws.Nodup ∧ (∀ w ∈ ws, C w) ∧ 2^n ≤ ws.length

def fixed (C : Vec β → Prop) (p : β) (w : Vec β) := C w ∧ w p = false

theorem pivot {C : Vec β → Prop} (sp : Space C) {n : Nat} (big : Dim C (n+1)) :
    ∃ p v, C v ∧ v p = true ∧ Space (fixed C p) ∧ Dim (fixed C p) n := by
  obtain ⟨l,nd,sub,h⟩ := big
  rw [Nat.pow_succ] at h
  have two : 2 ≤ l.length := by have := Nat.pow_pos (by decide : 0 < 2) (n := n); omega
  have has : ∃ v ∈ l, ∃ p, v p = true := by
    cases l with
    | nil => simp at two
    | cons a l =>
      cases l with
      | nil => simp at two
      | cons b t =>
        apply byContradiction
        intro no
        have eq : a = b := by
          funext p
          have e (x) (m : x ∈ a::b::t) : x p = false :=
            Bool.eq_false_iff.mpr (fun q => no ⟨x,m,p,q⟩)
          exact (e _ (by simp)).trans (e _ (by simp)).symm
        exact (List.nodup_cons.mp nd).1 (by simp [eq])
  obtain ⟨v,hv,p,one⟩ := has
  refine ⟨p,v,sub _ hv,one,⟨⟨sp.zero,rfl⟩,?_⟩,?_⟩
  · intro x y a b
    exact ⟨sp.plus a.1 b.1,by simp [add,a.2,b.2]⟩
  let test := fun w : Vec β => w p
  have ls := (List.filter_append_perm test l).length_eq
  rw [List.length_append] at ls
  by_cases lo : 2^n ≤ (l.filter test).length
  · have inj (a b : Vec β) (e : add v a = add v b) : a = b := by
      funext i
      have q := congrFun e i
      simp [add] at q
      exact q
    refine ⟨(l.filter test).map (add v),map_nd (nd.filter _) _ inj,?_,by simpa using lo⟩
    intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    obtain ⟨m,t⟩ := List.mem_filter.mp hx
    change x p = true at t
    exact ⟨sp.plus (sub _ hv) (sub _ m),by simp [add,one,t]⟩
  · refine ⟨l.filter (fun w => !test w),nd.filter _,?_,by omega⟩
    intro w hw
    obtain ⟨m,t⟩ := List.mem_filter.mp hw
    exact ⟨sub _ m,by simpa [test] using t⟩

theorem systematic {n : Nat} {C : Vec β → Prop} (sp : Space C) (dim : Dim C n) :
    ∃ E : Code (Fin n) β, ∀ x, C (E.enc x) := by
  induction n generalizing C with
  | zero =>
    exact ⟨⟨fun _ => nilV,rfl,fun _ _ => rfl,Fin.elim0,fun _ i => Fin.elim0 i⟩,fun _ => sp.zero⟩
  | succ n ih =>
    obtain ⟨p,v,hv,vp,s,d⟩ := pivot sp dim
    obtain ⟨E,he⟩ := ih s d
    let e := add v (E.enc (fun j => v (E.tap j)))
    have he0 : e p = true := by simp [e,add,vp,(he _).2]
    have he1 (j) : e (E.tap j) = false := by simp [e,add,E.systematic]
    let enc := fun x : Vec (Fin (n+1)) => add (scale (x 0) e) (E.enc (fun j => x j.succ))
    let tap : Fin (n+1) → β := Fin.cases p E.tap
    refine ⟨⟨enc,?_,?_,tap,?_⟩,?_⟩
    · change add (scale false e) (E.enc nilV) = _
      rw [E.zero]; funext i; simp [add,scale,nilV]
    · intro x y
      change add _ (E.enc (add (fun j => x j.succ) (fun j => y j.succ))) = _
      rw [E.lin]
      funext i
      have aux : ∀ a b c d t : Bool,
          (((a ^^ b) && t) ^^ (c ^^ d)) = (((a && t) ^^ c) ^^ ((b && t) ^^ d)) := by decide
      exact aux _ _ _ _ _
    · intro x j
      cases j using Fin.cases with
      | zero =>
        change enc x p = _
        simp only [enc,add,scale,he0,(he _).2,Bool.and_true,Bool.xor_false]
      | succ k =>
        change enc x (E.tap k) = _
        simp [enc,add,scale,he1,E.systematic]
    · intro x
      change C (enc x)
      apply sp.plus _ (he _).1
      cases x 0
      · have z : scale false e = nilV := by funext i; simp [scale,nilV]
        rw [z]; exact sp.zero
      · have z : scale true e = e := by funext i; simp [scale]
        rw [z]; exact sp.plus hv (he _).1
end Audit.C8
