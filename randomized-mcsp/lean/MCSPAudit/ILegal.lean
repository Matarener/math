import MCSPAudit.IReduce
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

def LinkOk (I : Row) (a : Link) := ∀ w, a.guess = some w → w.src ∈ I
def TreeOk (I l : Row) : Raw → Prop
  | .reg j => j ∈ l
  | .stop a => LinkOk I a
  | .node _ _ a b => TreeOk I l a ∧ TreeOk I l b
def ForestOk (I l : Row) (ts : Grove) :=
  ∀ t ∈ ts, TreeOk I l t.1 ∧ LinkOk I t.2
variable {I l : Row} {j : Nat} {v : Raw} {ts : Grove}

theorem subst_ok (h : TreeOk I l v) (a : ForestOk I (j::l) ts) :
    ForestOk I l (plug j v ts) := by
  have step (t : Raw) (e : TreeOk I (j::l) t) : TreeOk I l (Raw.fill j v t) := by
    induction t with
    | reg k =>
      rw [Raw.fill]; split
      · exact h
      next ne => exact (List.mem_cons.mp e).resolve_left ne
    | stop _ => exact e
    | node _ _ _ _ left right => exact ⟨left e.1,right e.2⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact ⟨step _ (a _ hu).1,(a _ hu).2⟩

theorem forest_ok (o : Wire) (w : Guesses) (hw : ∀ i, (w i).src ∈ I)
    (p : Prog) (h : usesIn o p ⊆ l) (i j : Nat) (s : Env) :
    ForestOk I l (growForest o w p i j s) := by
  induction p generalizing l i j s with
  | nil => simp [ForestOk,growForest,TreeOk,LinkOk,h (show o.src ∈ usesIn o [] by simp [usesIn])]
  | cons g p ih =>
    have args : g.args ⊆ l := fun _ u => h (List.mem_append_left _ u)
    have tail : usesIn o p ⊆ g.dst::l := by
      intro t ht
      by_cases e : t = g.dst
      · exact List.mem_cons.mpr (.inl e)
      · exact List.mem_cons_of_mem _ (h (List.mem_append_right _
          (List.mem_filter.mpr ⟨ht,by simp [e]⟩)))
    cases g with
    | bin g =>
      have a := ih tail (i+1) (j+1) (fun x => step g (s x))
      have b : TreeOk I l (single j g) :=
        ⟨args List.mem_cons_self,args (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      have u : LinkOk I (hintW w i (.bin g) s) := by simp [LinkOk,hintW,hw]
      rw [growForest,Cut.insert]
      split
      · exact subst_ok b a
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|e
        · exact ⟨b,u⟩
        · exact subst_ok (v := .stop _) u a t e
    | ask q =>
      have a := ih tail (i+1) j (fun x => tick (.ask q) (s x))
      have u : LinkOk I (answer o w q p i s) := by
        unfold answer LinkOk
        split <;> simp [hw]
      rw [growForest,lock]
      intro t ht
      rcases List.mem_append.mp ht with e|e
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp e
        exact ⟨args hr,by simp [LinkOk]⟩
      rcases List.mem_cons.mp e with rfl|e
      · exact ⟨u,by simp [LinkOk]⟩
      · exact subst_ok (v := .stop _) u a t e

end Audit.IR
