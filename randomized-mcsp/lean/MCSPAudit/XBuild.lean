import MCSPAudit.XRows
namespace Audit.X7
open Program Packing Spec.Test

inductive Can (heavy : Signal → Prop) : (Signal → Prop) → Nat → Forms → Prop
  | done {pool fs} : (∀ f ∈ fs, pool f) → Can heavy pool 0 fs
  | gate {pool a b s fs} : pool a → pool b → heavy (plus a b) →
      Can heavy (fun f => pool f ∨ f = plus a b) s fs → Can heavy pool (s+1) fs
  | skip {pool s fs} : Can heavy pool s fs → Can heavy pool (s+1) fs

structure Layout (heavy pool : Signal → Prop) (s : Nat) (fs : Forms)
    (M : Matrix) (ex : Forms) : Prop where
  size : M.flatten.length + ex.length ≤ s + fs.length
  rows : M.length ≤ fs.length + ex.length
  leaves : ∀ f ∈ M.flatten, pool f
  extra : ∀ f ∈ ex, heavy f
  sound : ∀ x, Null M x → Silent fs x
  pack : ∀ ids x ms, Moves ids x ms → (∀ f ∈ M.flatten, fits ms x f) →
    ∃ us, Moves ids x us ∧ (∀ d ∈ us, Silent fs d) ∧
      2*ms.length ≤ 2*us.length + act M.flatten x + act ex x + act fs x

theorem spend_rep (j : Nat) (c : Signal) (w : Signal → Nat) :
    spend (List.replicate j c) w = j*w c := by
  induction j with
  | zero => simp [spend]
  | succ j ih => rw [List.replicate_succ,spend_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem layout {heavy pool s fs} (h : Can heavy pool s fs) :
    ∃ M ex, Layout heavy pool s fs M ex := by
  induction h with
  | @done pool fs used =>
    let M := fs.map (fun f => [f])
    have e : M.flatten = fs := by
      unfold M
      clear used
      induction fs <;> simp_all
    refine ⟨M,[],by simp [e],by simp [M],by rwa [e],by simp,?_,?_⟩
    · intro x hx f hf
      simpa [val] using hx [f] (List.mem_map_of_mem (f := fun f => [f]) hf)
    · rw [e]
      intro ids x ms hm ok
      let us := ms.filter (fun d => !fs.any (fun f => f d))
      have sub : us.Sublist ms := List.filter_sublist
      have l : ms.length ≤ us.length + act fs x := by
        have n := (List.filter_append_perm (fun d => fs.any (fun f => f d)) ms).length_eq
        rw [List.length_append,← List.countP_eq_length_filter] at n
        have est (t : Forms) (st : t ⊆ fs) :
            ms.countP (fun d => t.any (fun f => f d)) ≤ act t x := by
          induction t with
          | nil => simp [act]
          | cons a t ih =>
            obtain ⟨u,v⟩ := List.cons_subset.mp st
            simp only [List.any_cons,act_cons]
            exact Nat.le_trans (count_or ms a _) (Nat.add_le_add (ok a u).2 (ih v))
        have := est fs (List.Subset.refl _)
        unfold us; omega
      refine ⟨us,⟨fun _ h => hm.touch _ (sub.subset h),
        fun i => Nat.le_trans sub.countP_le (hm.sep i)⟩,?_,by omega⟩
      intro d hd
      have q := (List.mem_filter.mp hd).2
      simpa [Silent,List.any_eq_true] using q
  | skip _ ih =>
    obtain ⟨M,ex,h⟩ := ih
    exact ⟨M,ex,{h with size := by have := h.size; omega}⟩
  | @gate pool a b s fs ha hb hc _ ih =>
    obtain ⟨M,ex,h⟩ := ih
    by_cases z : plus a b ∈ M.flatten
    · obtain ⟨T,j,t⟩ := redo M a b z
      refine ⟨T,List.replicate j (plus a b) ++ ex,?_,?_,?_,?_,fun x e => h.sound x (t.sound x e),?_⟩
      · have eq := t.sum (fun _ => 1)
        simp only [spend_one,Nat.mul_one] at eq
        rw [List.length_append,List.length_replicate]
        have := h.size; omega
      · rw [List.length_append,List.length_replicate]
        have := h.rows; have := t.len; omega
      · intro f hf
        rcases t.new _ hf with rfl|rfl|⟨m,n⟩
        · exact ha
        · exact hb
        · exact (h.leaves f m).resolve_right n
      · intro f hf
        rcases List.mem_append.mp hf with u|u
        · rw [(List.mem_replicate.mp u).2]; exact hc
        · exact h.extra f u
      · intro ids x ms hm ok
        obtain ⟨ns,mn,keep,addc,loss⟩ := charge hm (ok a t.take.1) (ok b t.take.2)
        obtain ⟨us,mu,good,budget⟩ := h.pack ids x ns mn (by
          intro f hf
          rcases t.old f hf with rfl|m
          · exact addc
          · exact keep _ (ok _ m))
        refine ⟨us,mu,good,?_⟩
        have eq := t.sum (fun f => (f x).toNat)
        rw [spend_act,spend_act,Nat.add_mul,Nat.one_mul] at eq
        rw [← spend_act (List.replicate _ _ ++ ex),spend_app,spend_rep,spend_act]
        omega
    · exact ⟨M,ex,by
        refine ⟨by have := h.size; omega,h.rows,?_,h.extra,h.sound,h.pack⟩
        intro f hf; exact (h.leaves f hf).resolve_right (fun e => z (e ▸ hf))⟩
end Audit.X7
