import MCSPAudit.OWires
namespace Audit.O11
open Program Cut Packing Repair
open Spec hiding wt charge charge_cons fixed_advice coupled_lower weighted_errors
def hintW (w : Guesses) (i : Nat) (g : Inst) (s : Env) : Link :=
  ⟨fun x => val g (s x),some (w i)⟩

def mistakesAt (o : Wire) (w : Guesses) (x : Bits) : Prog → Nat → Env → Nat
  | [],_,_ => 0
  | g::p,i,s => wt o g p * err x (hintW w i g s) +
    mistakesAt o w x p (i+1) (fun a => tick g (s a))

def U0 (o : Wire) (p : Prog) (w : Guesses) (x : Bits) := mistakesAt o w x p 0 id

variable {Ω : List Bits} {ids : List Nat} {ns : Noise} {gap : Int}

def charge (Ω : List Bits) (ns : Noise) (o : Wire) (p : Prog) (s : Env) :=
  joint Ω ns (fun x y => (GD o p (s x) (s y) : Int))

theorem charge_cons (Ω : List Bits) (ns : Noise) (o : Wire) (g : Inst) (p : Prog) (s : Env) :
    charge Ω ns o (g::p) s =
      (wt o g p : Int)*cost Ω ns (fun x => val g (s x)) +
      charge Ω ns o p (fun x => tick g (s x)) := by
  unfold charge cost joint
  simp only [GD,Int.natCast_add,Int.natCast_mul,sa,sl]

theorem fixed_advice (h : Spectrum Ω ids ns gap) (six : Six Ω ids) (nd : ids.Nodup)
    (pos : 0 < mass Ω) (ne : ids ≠ []) (o : Wire) (p : Prog) (s : Env) (i : Nat)
    (prev : Guesses) (valid : ∀ j, (prev j).src ∈ ids) :
    ∃ w : Guesses, (∀ j, (w j).src ∈ ids) ∧ (∀ j, j < i → w j = prev j) ∧
      2*gap*(total Ω (fun x => mistakesAt o w x p i s) : Int) ≤
        13*(3*mass Ω*mass ns*(W o p : Int) - 4*charge Ω ns o p s) := by
  induction p generalizing s i prev with
  | nil =>
    refine ⟨prev,valid,fun _ _ => rfl,?_⟩
    simp [total_cast,mistakesAt,W,charge,joint,GD,konst]
  | cons g p ih =>
    obtain ⟨u,hu,price⟩ := local_repair h six nd pos ne (fun x => val g (s x))
    let next : Guesses := fun j => if j = i then u else prev j
    have ok (j) : (next j).src ∈ ids := by unfold next; split; exact hu; exact valid j
    obtain ⟨w,hw,pref,tail⟩ := ih (fun x => tick g (s x)) (i+1) next ok
    refine ⟨w,hw,fun j hj => (pref j (by omega)).trans (if_neg (by omega : j ≠ i)),?_⟩
    have eq : w i = u := (pref i (by omega)).trans (if_pos rfl)
    have e (x : Bits) : err x (hintW w i g s) = diff (val g (s x)) (u.read x) := by
      rw [hintW,err,eq]
      change (if u.read x = val g (s x) then 0 else 1) = _
      cases u.read x <;> cases val g (s x) <;> decide
    rw [charge_cons,W,total_cast,Int.natCast_add]
    rw [total_cast] at tail
    simp only [mistakesAt,e,Int.natCast_add,Int.natCast_mul,sa,sl]
    have up := Int.mul_le_mul_of_nonneg_left price (show (0:Int) ≤ wt o g p by omega)
    unfold mistakes wt at up
    unfold wt
    grind

variable {Ω A : List Bits} {ids P : List Nat} {ns : Noise} {gap : Int}
  {o : Wire} {p : Prog} {R b : Nat}

theorem coupled_lower (s : Good Ω A o p ids P R b) (h : Spectrum Ω ids ns gap)
    (six : Six Ω ids) (ne : ids ≠ []) :
    let k := penalty p ids.length P.length R b
    3*mass Ω*mass ns*(W o p : Int) - 4*charge Ω ns o p id ≤
      mass Ω*mass ns*(3*(((S p+excess p) : Int)+1-2*mass ids)+4*k) := by
  obtain ⟨r,len,low⟩ := lower s
  have u := sle Ω (fun x hx => sle ns (fun v hv =>
    Int.ofNat_le.mpr (Nat.le_trans (Nat.le_add_right _ _) (low x hx (v x) (closed h hv hx)))))
  simp only [Int.natCast_add,sa,konst] at u
  have q := raw_bound h six s.nd (mass_pos s.pos) ne r
  have e := balanced_cost h
  unfold joint at q e
  unfold charge joint
  simp only [id_eq]
  have l : ((S p+excess p) : Int)+1 = mass ids + mass r + W o p := by unfold Spec.mass; omega
  rw [l]
  grind

/-- One fixed choice on the entire program. With gamma = gap/(2*|ns|)
the second inequality is E U ≤ 39*tau/(4*gamma). -/
theorem weighted_errors (s : Good Ω A o p ids P R b) (h : Spectrum Ω ids ns gap)
    (six : Six Ω ids) (ne : ids ≠ []) :
    let k := penalty p ids.length P.length R b
    let τ := slack (S p+excess p) ids.length k
    ∃ w : Guesses, (∀ j, (w j).src ∈ ids) ∧
      2*gap*(total Ω (U0 o p w) : Int) ≤ 13*mass Ω*mass ns*(3*(τ : Int)-2*k) ∧
      2*gap*(total Ω (U0 o p w) : Int) ≤ 39*mass Ω*mass ns*τ := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil ids ne
  obtain ⟨w,ok,_,q⟩ := fixed_advice h six s.nd (mass_pos s.pos) ne o p id 0
    (fun _ => ⟨i,false⟩) (fun _ => hi)
  let k := penalty p ids.length P.length R b
  let τ := slack (S p+excess p) ids.length k
  have sign := (mean s).1
  have e : (τ : Int) = ((S p+excess p) : Int)+1+2*k-2*mass ids := by
    unfold τ slack Spec.mass k; omega
  have t := coupled_lower s h six ne
  have kpos : 0 ≤ mass Ω*mass ns*k := Int.mul_nonneg
    (Int.le_of_lt (Int.mul_pos (mass_pos s.pos) h.positive)) (by omega)
  change 2*gap*(total Ω (U0 o p w) : Int) ≤ _ at q
  refine ⟨w,ok,?_⟩
  dsimp only
  rw [e]
  unfold k at kpos
  grind


end Audit.O11
