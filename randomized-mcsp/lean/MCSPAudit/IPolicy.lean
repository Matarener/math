import MCSPAudit.IScan
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

def Amb (U : Domain) (h : List Signal) (f : Signal) :=
  ∃ x y, U x ∧ U y ∧ (∀ a ∈ h, a x = a y) ∧ f x ≠ f y

noncomputable def takePins (U : Domain) (s : Env) (h : List Signal) (q : Query) :=
  if Amb U h (signal s (.ask q)) then q.args else []

def Tracks (U : Domain) (t : Tap) : Prog → Env → List Signal → Prop
  | [],_,_ => True
  | .bin g::p,s,h => Tracks U t p (advance s (.bin g)) h
  | .ask q::p,s,h => t p = takePins U s h q ∧
      Tracks U t p (advance s (.ask q)) (signal s (.ask q)::h)

theorem tracks_ext {U t u p s h} (a : Tracks U t p s h) (eq : ∀ z : Prog,
    z.length < p.length → t z = u z) : Tracks U u p s h := by
  induction p generalizing s h with
  | nil => trivial
  | cons g p ih =>
    have e (z : Prog) (hz : z.length < p.length) := eq z (by simp;omega)
    cases g with
    | bin g => exact ih a e
    | ask q => exact ⟨(eq p (by simp)).symm.trans a.1,ih a.2 e⟩

theorem tracking (U : Domain) (p : Prog) (s : Env) (h : List Signal) :
    ∃ t, Tracks U t p s h := by
  induction p generalizing s h with
  | nil => exact ⟨fun _ => [],trivial⟩
  | cons g p ih =>
    cases g with
    | bin g => exact ih (advance s (.bin g)) h
    | ask q =>
      obtain ⟨t,a⟩ := ih (advance s (.ask q)) (signal s (.ask q)::h)
      refine ⟨fun z => if z.length = p.length then takePins U s h q else t z,
        by simp,tracks_ext a ?_⟩
      exact fun z hz => (if_neg (Nat.ne_of_lt hz)).symm

theorem silent {U t p s h} (a : Tracks U t p s h) (o : Wire)
    (x y : Bits) (hx : U x) (hy : U y) (past : ∀ f ∈ h, f x = f y)
    (d : Bits) (eq : s y = add (s x) d)
    (z : ∀ b ∈ scan t o p d, b = false) :
    eval o p (s y) = eval o p (s x) := by
  induction p generalizing s h d with
  | nil =>
    have e := z (d o.src) (by simp [scan])
    simp [eval,Wire.read,eq,add,e]
  | cons g p ih =>
    cases g with
    | bin g =>
      have m : g.isAnd = true → d g.left.src = false ∧ d g.right.src = false :=
        fun e => ⟨z _ (by simp [scan,e]),z _ (by simp [scan,e])⟩
      apply ih (s := advance s (.bin g)) (h := h) a past (lin g d)
      · change step g (s y) = add (step g (s x)) (lin g d)
        rw [eq,step_diff _ _ _ m]
      · exact fun b hb => z b (by cases e : g.isAnd <;> simp [scan,e,hb])
    | ask q =>
      have same : signal s (.ask q) x = signal s (.ask q) y := by
        apply byContradiction
        intro ne
        have w : t p = q.args := a.1.trans
          (if_pos (show Amb U h (signal s (.ask q)) from ⟨x,y,hx,hy,past,ne⟩))
        apply ne
        apply same_val
        intro i hi
        have hi' : i ∈ t p := w.symm ▸ hi
        have e : d i = false := z _ (List.mem_append.mpr (.inl (List.mem_map_of_mem hi')))
        simp [eq,add,e]
      apply ih a.2 _ (write d q.dst false)
      · funext i
        by_cases e : i = q.dst
        · simpa [advance,tick,Inst.dst,write,e,add,signal] using same.symm
        · simp [advance,tick,Inst.dst,write,e,add,eq]
      · exact fun b hb => z b (List.mem_append.mpr (.inr hb))
      · intro f hf
        rcases List.mem_cons.mp hf with rfl|hf
        · exact same
        · exact past f hf

end Audit.IR
