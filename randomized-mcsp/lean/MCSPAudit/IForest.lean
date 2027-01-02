import MCSPAudit.IPair
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

/-- Cut only the inputs to informative queries. Replies become constant
leaves at the anchor. The leaf cost is tracked separately below. -/
def grove (t : Tap) (o : Wire) (w : Guesses) : Prog → Nat → Nat → Env → Grove
  | [],_,_,s => [(.reg o.src,⟨fun x => s x o.src,none⟩)]
  | .bin g::p,i,j,s => Cut.insert j g (hintW w i (.bin g) s)
      (grove t o w p (i+1) (j+1) (fun x => step g (s x)))
  | .ask q::p,i,j,s => fixArgs s (t p) ++
      plug q.dst (.stop ⟨signal s (.ask q),none⟩)
        (grove t o w p (i+1) j (advance s (.ask q)))

theorem anchor (t : Tap) (o : Wire) (w : Guesses) (p : Prog) (i j) (s : Env) (x) :
    Sat x x (s x) (grove t o w p i j s) := by
  induction p generalizing i j s with
  | nil => simp [Sat,grove,Raw.eval]
  | cons g p ih =>
    cases g with
    | bin a => exact insert_self x (s x) j a _ _ rfl (ih (i+1) (j+1) (fun z => step a (s z)))
    | ask q =>
      rw [grove,sat_app,plug_sat]
      exact ⟨by simp [Sat,fixArgs,Raw.eval],ih (i+1) j (advance s (.ask q))⟩

theorem recover {U t p s h} (tr : Tracks U t p s h)
    (o : Wire) (w : Guesses) (i j : Nat) (x y : Bits) (hx : U x) (hy : U y)
    (past : ∀ a ∈ h, a x = a y)
    (ok : Sat x y (s y) (grove t o w p i j s)) :
    eval o p (s y) = eval o p (s x) := by
  induction p generalizing s h i j with
  | nil =>
    simp [Sat,grove,Raw.eval,Link.val] at ok
    simp [eval,Wire.read,ok]
  | cons g p ih =>
    cases g with
    | bin g =>
      rw [grove] at ok
      exact ih (s := advance s (.bin g)) (h := h) tr (i+1) (j+1) past
        (insert_sound x y (s y) j g _ _ ok)
    | ask q =>
      rw [grove,sat_app,plug_sat] at ok
      have e : signal s (.ask q) x = signal s (.ask q) y := by
        apply byContradiction
        intro ne
        have u : t p = q.args := tr.1.trans (if_pos
          (show Amb U h (signal s (.ask q)) from ⟨x,y,hx,hy,past,ne⟩))
        have a := ok.1
        rw [u] at a
        exact ne (same_val _ _ _ (fun _ hi => ((tip q s x y).mp a _ hi).symm))
      have q1 := ok.2
      simp only [Raw.eval,Link.val,e] at q1
      apply ih tr.2 (i+1) j _ q1
      intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact e
      · exact past f hf

theorem inventory_ok (t : Tap) (o : Wire) (w : Guesses) (p : Prog) (i j) (s : Env) :
    (inventory (grove t o w p i j s)).Perm (source (ordinary p) j) := by
  induction p generalizing i j s with
  | nil => exact .nil
  | cons g p ih =>
    cases g with
    | bin a =>
      rw [grove,ordinary,source]
      exact (insert_perm ..).trans ((ih _ _ _).cons _)
    | ask q =>
      rw [grove,ordinary]
      refine List.Perm.trans ?_ (ih (i+1) j (advance s (.ask q)))
      have e : inventory (fixArgs s (t p)) = [] := by simp [inventory,fixArgs,Raw.tags]
      rw [inv_app,e,List.nil_append]
      apply List.perm_iff_count.mpr
      intro a
      change (inventory (plug _ (.stop _) _)).count a = _
      rw [plug_count]; simp [Raw.tags]


end Audit.IR
