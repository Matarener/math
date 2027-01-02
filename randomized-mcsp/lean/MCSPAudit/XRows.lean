import MCSPAudit.XMoves
namespace Audit.X7
open Program Packing Spec.Test Classical
abbrev Matrix := List Forms
def val (x : Bits) : Forms → Bool
  | [] => false
  | f::t => f x ^^ val x t
def Null (M : Matrix) (x : Bits) := ∀ t ∈ M, val x t = false
def spend {α : Type} (l : List α) (w : α → Nat) := (l.map w).sum
theorem spend_app {α : Type} (l r : List α) (w : α → Nat) :
    spend (l++r) w = spend l w + spend r w := by simp [spend]
theorem spend_cons {α : Type} (a : α) (l : List α) (w : α → Nat) :
    spend (a::l) w = w a + spend l w := by simp [spend]
theorem spend_one {α : Type} (l : List α) : spend l (fun _ => 1) = l.length := by
  induction l <;> simp_all [spend,Nat.add_comm]
theorem spend_act (l : Forms) (x : Bits) : spend l (fun f => (f x).toNat) = act l x := by
  induction l with
  | nil => rfl
  | cons f t ih => rw [spend_cons,act_cons,ih]

noncomputable def replace (c : Signal) (u : Forms) (t : Forms) :=
  t.flatMap (fun f => if f = c then u else [f])

theorem val_app (x : Bits) (s t : Forms) : val x (s++t) = (val x s ^^ val x t) := by
  induction s <;> simp_all [val]
theorem val_replace (c : Signal) (u t : Forms) (x : Bits) (eq : val x u = c x) :
    val x (replace c u t) = val x t := by
  induction t with
  | nil => rfl
  | cons f t ih =>
    by_cases h : f = c <;> simp [replace] at ih <;> simp [replace,h,val_app,ih,eq,val]

theorem spent (M : Matrix) (c : Signal) (u : Forms) (w : Signal → Nat) :
    spend (M.map (replace c u)).flatten w + M.flatten.count c * w c =
      spend M.flatten w + M.flatten.count c * spend u w := by
  have row (t : Forms) : spend (replace c u t) w + t.count c * w c =
      spend t w + t.count c * spend u w := by
    induction t with
    | nil => simp [spend,replace]
    | cons f t ih =>
      rw [show replace c u (f::t) = (if f=c then u else [f]) ++ replace c u t by rfl,
          spend_app,spend_cons,List.count_cons,Nat.add_mul,Nat.add_mul]
      by_cases h : f = c
      · subst f; simp; omega
      · simp [h,spend]; unfold spend at ih; omega
  induction M with
  | nil => simp [spend]
  | cons t M ih =>
    simp only [List.map_cons,List.flatten_cons,spend_app,List.count_append,Nat.add_mul]
    have := row t
    omega

structure Redo (M T : Matrix) (c a b : Signal) (j : Nat) : Prop where
  len : T.length ≤ M.length + j
  take : a ∈ T.flatten ∧ b ∈ T.flatten
  old : ∀ f ∈ M.flatten, f = c ∨ f ∈ T.flatten
  new : ∀ f ∈ T.flatten, f = a ∨ f = b ∨ (f ∈ M.flatten ∧ f ≠ c)
  sound : ∀ x, Null T x → Null M x
  sum : ∀ w, spend T.flatten w + (j+1)*w c = spend M.flatten w + w a + w b

theorem redo (M : Matrix) (a b : Signal) (hc : plus a b ∈ M.flatten) :
    ∃ T j, Redo M T (plus a b) a b j := by
  let c := plus a b
  let n := M.flatten.count c
  have hn : 0 < n := List.count_pos_iff.mpr hc
  have old (u : Forms) (f) (hf : f ∈ M.flatten) (ne : f ≠ c) :
      f ∈ (M.map (replace c u)).flatten := by
    obtain ⟨t,ht,hf⟩ := List.mem_flatten.mp hf
    exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem ht,
      List.mem_flatMap.mpr ⟨f,hf,by simp [ne]⟩⟩
  have new (u : Forms) (f) (hf : f ∈ (M.map (replace c u)).flatten) :
      f ∈ u ∨ (f ∈ M.flatten ∧ f ≠ c) := by
    obtain ⟨v,hv,e⟩ := List.mem_flatten.mp hf
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    obtain ⟨g,hg,k⟩ := List.mem_flatMap.mp e
    by_cases p : g = c
    · exact .inl (by simpa [p] using k)
    · simp [p] at k; subst f; exact .inr ⟨List.mem_flatten.mpr ⟨_,ht,hg⟩,p⟩
  have null (u) (x) (e : val x u = c x) (h : Null (M.map (replace c u)) x) : Null M x :=
    fun t ht => (val_replace c u t x e).symm.trans (h _ (List.mem_map_of_mem ht))
  by_cases one : n = 1
  · let T := M.map (replace c [a,b])
    have take (f : Signal) (hf : f ∈ [a,b]) : f ∈ T.flatten := by
      obtain ⟨t,ht,k⟩ := List.mem_flatten.mp hc
      exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem ht,List.mem_flatMap.mpr ⟨c,k,by simp [hf]⟩⟩
    refine ⟨T,0,by simp [T],⟨take a (by simp),take b (by simp)⟩,?_,?_,?_,?_⟩
    · exact fun f hf => or_iff_not_imp_left.mpr (old _ f hf)
    · intro f hf; simpa [or_assoc,c] using new _ f hf
    · exact fun x => null _ x (by simp [val,c,plus])
    · intro w
      have k := spent M c [a,b] w
      change M.flatten.count c = 1 at one
      rw [one] at k
      simpa [spend,T,c,Nat.add_assoc] using k
  · let T := [a,b]::M.map (replace c [])
    refine ⟨T,n-1,?_,by simp [T],?_,?_,?_,?_⟩
    · simp only [T,List.length_cons,List.length_map]; omega
    · intro f hf; apply or_iff_not_imp_left.mpr; intro ne
      exact List.mem_append_right _ (old [] f hf ne)
    · intro f hf
      simp only [T,List.flatten_cons,List.mem_append] at hf
      rcases hf with h|h
      · simp at h; exact h.imp_right Or.inl
      · exact .inr (.inr ((new [] f h).resolve_left (by simp)))
    · intro x h
      have e := h _ List.mem_cons_self
      simp [val] at e
      apply null [] x _ (fun t ht => h t (List.mem_cons_of_mem _ ht))
      simp [val,c,plus,e]
    · intro w
      have k := spent M c [] w
      rw [Nat.sub_add_cancel hn]
      simp only [T,List.flatten_cons,spend_app]
      change spend _ w + n * w c = _ at k
      change spend [a,b] w + spend (M.map (replace c [])).flatten w + n*w c = _
      simp [spend] at k ⊢
      omega
end Audit.X7
