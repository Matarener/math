import MCSPAudit.YFlow
namespace Audit.Anchor
open Program Cut Packing Repair O11 IR X7 Comp Classical
noncomputable section

def Matches (z : State) (x y d : Bits) := ∀ i, y i = (x i ^^ z.f i d)

theorem next_bin {t p x y d z g} (m : Matches z x y d)
    (h : Silent (move t p x z (.bin g)).rows d) :
    Matches (move t p x z (.bin g)) (step g x) (step g y) d := by
  intro i
  by_cases e : i = g.dst
  · have u := local_rule (a := z.f g.left.src) (b := z.f g.right.src)
      (rows := z.rows) (d := d) g.isAnd (g.left.read x) (g.right.read x)
      (fun _ hf => h _ (List.mem_append_left _ hf)) (fun _ hf => h _ (List.mem_append_right _ hf))
    have wire (w : Wire) : w.read y = (w.read x ^^ z.f w.src d) := by
      unfold Wire.read
      rw [m]; cases x w.src <;> cases w.sign <;> cases z.f w.src d <;> decide
    have bit (k l r a b n : Bool) :
        (logic k (l ^^ a) (r ^^ b) ^^ n) = ((logic k l r ^^ n) ^^ delta k l r a b) := by
      unfold delta
      cases logic k l r <;> cases logic k (l ^^ a) (r ^^ b) <;> cases n <;> decide
    simp only [step,write,e,if_pos,move,put,u,wire]
    exact bit _ _ _ _ _ _
  · simp [move,put,step,write,e,m i]

theorem sound {U t p s h x y d z} (tr : Tracks U t p s h) (o : Wire)
    (hx : U x) (hy : U y) (past : ∀ f ∈ h, f x = f y)
    (m : Matches z (s x) (s y) d)
    (hz : Silent (finish o (walk t p (s x) z)) d) :
    eval o p (s y) = eval o p (s x) := by
  induction p generalizing s h z with
  | nil =>
    have q : z.f o.src d = false := hz _ (by simp [finish,walk])
    simp [eval,Wire.read,m o.src,q]
  | cons g p ih =>
    have near : Silent (move t p (s x) z g).rows d := fun _ hf =>
      hz _ (List.mem_append_left _ (sub t p (tick g (s x)) _ hf))
    cases g with
    | bin g =>
      exact ih (s := advance s (.bin g)) (h := h) tr past (next_bin m near) hz
    | ask q =>
      have same : signal s (.ask q) x = signal s (.ask q) y := by
        apply byContradiction
        intro ne
        have eq : t p = q.args := tr.1.trans
          (if_pos (show Amb U h (signal s (.ask q)) from ⟨x,y,hx,hy,past,ne⟩))
        apply ne
        apply same_val
        intro i hi
        have e : z.f i d = false := near _ (List.mem_append_right _
          (List.mem_map_of_mem (f := z.f) (show i ∈ t p from eq.symm ▸ hi)))
        simp [m i,e]
      apply ih (s := advance s (.ask q)) (h := signal s (.ask q)::h)
        (z := move t p (s x) z (.ask q)) tr.2 _ _ hz
      · intro f hf
        rcases List.mem_cons.mp hf with rfl|hf
        · exact same
        · exact past f hf
      · intro i
        by_cases e : i = q.dst
        · simpa [advance,tick,write,Inst.dst,move,put,blank,e,signal] using same.symm
        · simp [advance,tick,write,Inst.dst,move,put,e,m i]

end
end Audit.Anchor
