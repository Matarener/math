import MCSPAudit.OAdvice
namespace Audit.O11
open Program Cut Packing Repair

def fixArgs (s : Env) (is : Row) : Grove :=
  is.map fun j => (.reg j,⟨fun x => s x j,none⟩)

def lock (q : Query) (s : Env) (b : Link) (ts : Grove) : Grove :=
  fixArgs s q.args ++ ((.stop b,⟨b.truth,none⟩) :: plug q.dst (.stop b) ts)

/-- At most two consumers can each use a fixed leaf. With three or
more, charge the literal leaves and the extra lock against fan-out excess. -/
def answer (o : Wire) (w : Guesses) (q : Query) (p : Prog) (i : Nat) (s : Env) : Link :=
  ⟨fun x => val (.ask q) (s x), if fan o (.ask q) p ≤ 2 then none else some (w i)⟩

def growForest (o : Wire) (w : Guesses) : Prog → Nat → Nat → Env → Grove
  | [],_,_,s => [(.reg o.src,⟨fun x => s x o.src,none⟩)]
  | .bin g::p,i,j,s => Cut.insert j g (hintW w i (.bin g) s)
      (growForest o w p (i+1) (j+1) (fun x => step g (s x)))
  | .ask q::p,i,j,s => lock q s (answer o w q p i s)
      (growForest o w p (i+1) j (fun x => tick (.ask q) (s x)))

theorem tip (q : Query) (s : Env) (x y) :
    Sat x y (s y) (fixArgs s q.args) ↔ ∀ i ∈ q.args, s y i = s x i := by
  simp [Sat,fixArgs,Raw.eval,Link.val]

theorem self_lock (q : Query) (s : Env) (b : Link) (ts : Grove) (x)
    (e : b.truth x = val (.ask q) (s x)) (h : Sat x x (tick (.ask q) (s x)) ts) :
    Sat x x (s x) (lock q s b ts) := by
  refine (sat_app ..).mpr ⟨(tip ..).mpr (fun _ _ => rfl),?_⟩
  have u : Sat x x (s x) (plug q.dst (.stop b) ts) := by
    rw [plug_sat,Raw.eval,Link.self,e]
    exact h
  intro t ht
  rcases List.mem_cons.mp ht with rfl|a
  · exact Link.self b x
  exact u _ a

theorem sound_lock (q : Query) (s : Env) (b : Link) (ts : Grove) (x y)
    (e : b.truth x = val (.ask q) (s x)) (h : Sat x y (s y) (lock q s b ts)) :
    Sat x y (tick (.ask q) (s y)) ts := by
  obtain ⟨a,t⟩ := (sat_app ..).mp h
  have args := (tip ..).mp a
  have eq : val (.ask q) (s y) = val (.ask q) (s x) := same_val _ _ _ args
  have r : b.val x y = b.truth x := t _ List.mem_cons_self
  have m : Sat x y (s y) (plug q.dst (.stop b) ts) :=
    fun z hz => t z (List.mem_cons_of_mem _ hz)
  rw [plug_sat,Raw.eval,r,e,← eq] at m
  exact m

theorem sound (o : Wire) (w : Guesses) (p : Prog) (i j) (s : Env) (x y : Bits)
    (h : Sat x y (s y) (growForest o w p i j s)) : eval o p (s y) = eval o p (s x) := by
  induction p generalizing i j s with
  | nil =>
    simp [Sat,growForest,Raw.eval,Link.val] at h
    simp [eval,Wire.read,h]
  | cons g p ih =>
    cases g with
    | bin a =>
      rw [growForest] at h
      exact ih (i+1) (j+1) (fun x => step a (s x)) (insert_sound x y (s y) j a _ _ h)
    | ask q =>
      rw [growForest] at h
      exact ih (i+1) j (fun x => tick (.ask q) (s x)) (sound_lock q s _ _ x y rfl h)

theorem self (o : Wire) (w : Guesses) (p : Prog) (i j) (s : Env) (x) :
    Sat x x (s x) (growForest o w p i j s) := by
  induction p generalizing i j s with
  | nil => simp [Sat,growForest,Raw.eval]
  | cons g p ih =>
    cases g with
    | bin a => exact insert_self x (s x) j a _ _ rfl (ih (i+1) (j+1) (fun z => step a (s z)))
    | ask q =>
      rw [growForest]
      exact self_lock q s _ _ x rfl (ih (i+1) j (fun z => tick (.ask q) (s z)))

theorem perm (o : Wire) (w : Guesses) (p : Prog) (i j) (s : Env) :
    (inventory (growForest o w p i j s)).Perm (source (ordinary p) j) := by
  induction p generalizing i j s with
  | nil => exact .nil
  | cons g p ih =>
    cases g with
    | bin a =>
      rw [growForest,ordinary,source]
      exact (insert_perm ..).trans ((ih _ _ _).cons _)
    | ask q =>
      rw [growForest,ordinary]
      refine List.Perm.trans ?_ (ih (i+1) j (fun z => tick (.ask q) (s z)))
      have e : inventory (fixArgs s q.args) = [] := by simp [inventory,fixArgs,Raw.tags]
      rw [lock,inv_app,e,List.nil_append]
      apply List.perm_iff_count.mpr
      intro a
      change (inventory (plug _ (.stop _) _)).count a = _
      rw [plug_count]; simp [Raw.tags]

end Audit.O11
