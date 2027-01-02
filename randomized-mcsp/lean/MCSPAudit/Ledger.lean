import MCSPAudit.Fanout

namespace Audit.Repair
open Cut Program

def zeroGate : Op → Bool → Bool → Bool → Bool → Nat := fun _ _ _ _ _ => 0
def inputs (x : Bits) : Meter := ⟨err x, fun _ => 0, zeroGate⟩
def roots (x : Bits) : Meter := ⟨fun _ => 0, err x, zeroGate⟩
def pins : Meter := ⟨pin,fun _ => 0,zeroGate⟩
def excepts : Meter := ⟨fun _ => 0,pin,zeroGate⟩
def losses : Meter := ⟨fun _ => 0,fun _ => 0,lost⟩
def H (o : Wire) (p : List Op) (w : Guesses) (B : Nat) :=
  (prepared o p (advice w) B).length - (initial o p (advice w)).length

theorem count_step (m : Meter) (o : Wire) (p : List Op) (g : Op) (i : Nat)
    (s : Env) (w : Guesses) (x y : Bits) :
    m.sum x y (s x) (s y) (build o (advice w) (g::p) i s) =
    m.sum x y (step g (s x)) (step g (s y))
      (build o (advice w) p (i+1) (fun z => step g (s z))) +
      gateFee m g (s x) (s y) + if consumers o g.dst p = 1 then 0 else
      consumers o g.dst p * m.leaf (link w i g s) + m.target (link w i g s) := by
  rw [build]
  have h := sum_insert m x y s i g w (build o (advice w) p (i+1) (fun z => step g (s z)))
  rw [uses_build,link_true] at h
  rw [link_true]
  exact h

theorem build_counts (o : Wire) (w : Guesses) (x y : Bits) (p : List Op) (i : Nat)
    (s : Env) (live : Live o p) :
    let ts := build o (advice w) p i s
    (inputs x).sum x x (s x) (s x) ts ≤ 2*errors o w x p i s ∧
    (roots x).sum x x (s x) (s x) ts ≤ errors o w x p i s ∧
    pins.sum x x (s x) (s x) ts = 0 ∧ excepts.sum x x (s x) (s x) ts = 1 ∧
    losses.sum x y (s x) (s y) ts = L p (s x) (s y) := by
  induction p generalizing i s with
  | nil => simp [build,Meter.sum,Meter.tree,inputs,roots,pins,excepts,losses,pin,err,errors,L]
  | cons g p ih =>
    have rest := ih (i+1) (fun z => step g (s z)) live.2
    have pos := live.1
    have free : pin (link w i g s) = 0 := rfl
    have le (d a : Nat) (hd : 0 < d) (ne : d ≠ 1) :
        d*a ≤ 2*((d-1)*a) ∧ a ≤ (d-1)*a := by
      rw [← Nat.mul_assoc]
      exact ⟨Nat.mul_le_mul_right _ (by omega),
        by simpa using Nat.mul_le_mul_right a (show 1 ≤ d-1 by omega)⟩
    simp only [count_step,errors,L]
    simp only [inputs,roots,pins,excepts,losses,free,gateFee,zeroGate,
      Nat.mul_zero,Nat.add_zero] at rest ⊢
    by_cases e : consumers o g.dst p = 1
    · simp only [e,if_true,Nat.sub_self,Nat.zero_mul] at *
      omega
    · have := le _ (err x (link w i g s)) pos e
      simp only [e,if_false]
      omega

theorem sum_app (m : Meter) (x y a b : Bits) (ts us : Grove) :
    m.sum x y a b (ts ++ us) = m.sum x y a b ts + m.sum x y a b us := by
  induction ts <;> simp_all [Meter.sum,Nat.add_assoc]

def Fee (m : Meter) (c : Nat) :=
  ∀ t : Bits → Bool, m.leaf ⟨t,none⟩ + m.target ⟨t,none⟩ = c

def Paid (m : Meter) (x y : Bits) (c : Nat) (t : Raw) (a : Chunk) :=
  m.tree x y x y a.root + m.sum x y x y a.more =
    m.tree x y x y t + a.more.length*c

theorem paid_detach {m : Meter} {x y : Bits} {c : Nat} (fee : Fee m c)
    (B : Nat) {t : Raw} {a : Chunk} (h : Paid m x y c t a) :
    Paid m x y c t (detach B a) := by
  unfold Paid at *
  unfold detach
  split
  · have := fee (fun z => a.root.eval z z z)
    simp only [Meter.tree,Meter.sum,List.length_cons,Nat.succ_mul]
    omega
  · exact h

theorem paid_chop {m : Meter} (x y : Bits) {c : Nat} (fee : Fee m c)
    {B : Nat} (pos : 0 < B) (t : Raw) :
    Paid m x y c t (chop B t) := by
  induction t with
  | reg | stop => simp [Paid,chop,Meter.sum]
  | node i g l r il ir =>
    have hl := paid_detach fee B il
    have hr := paid_detach fee B ir
    have ev (u : Raw) (z : Bits) :
        (detach B (chop B u)).root.eval z z z = u.eval z z z := by
      have a := (safe_detach pos (chop_safe pos u)).1
      exact a.agree z z (a.self z)
    unfold Paid at *
    simp only [chop,Meter.tree,ev,sum_app,List.length_append,Nat.add_mul]
    omega

theorem paid_split {m : Meter} (x y : Bits) {c : Nat} (fee : Fee m c)
    {B : Nat} (pos : 0 < B) (ts : Grove) :
    ts.length ≤ (splitAll B ts).length ∧
    m.sum x y x y (splitAll B ts) =
      m.sum x y x y ts + ((splitAll B ts).length - ts.length)*c := by
  induction ts with
  | nil => simp [splitAll,Meter.sum]
  | cons p ts ih =>
    have h := paid_chop x y fee pos p.1
    unfold Paid at h
    have e : splitAll B (p::ts) = ((chop B p.1).root,p.2) :: ((chop B p.1).more ++ splitAll B ts) := rfl
    rw [e]
    simp only [List.length_cons,List.length_append,Meter.sum,sum_app]
    rw [show (chop B p.1).more.length + (splitAll B ts).length + 1 - (ts.length + 1) =
      (chop B p.1).more.length + ((splitAll B ts).length - ts.length) by omega,Nat.add_mul]
    constructor <;> omega

theorem accounts (o : Wire) (p : List Op) (w : Guesses) (live : Live o p)
    {B : Nat} (pos : 0 < B) (x y : Bits) :
    let ts := prepared o p (advice w) B
    (inputs x).sum x x x x ts ≤ 2*U o p w x ∧
    (roots x).sum x x x x ts ≤ U o p w x ∧
    pins.sum x x x x ts = H o p w B ∧
    excepts.sum x x x x ts = H o p w B + 1 ∧
    losses.sum x y x y ts = L p x y := by
  let ts := initial o p (advice w)
  have h := build_counts o w x y p 0 id live
  have a := (paid_split x x (m := inputs x) (c := 0) (fun _ => rfl) pos ts).2
  have b := (paid_split x x (m := roots x) (c := 0) (fun _ => rfl) pos ts).2
  have d := (paid_split x x (m := pins) (c := 1) (fun _ => rfl) pos ts).2
  have e := (paid_split x x (m := excepts) (c := 1) (fun _ => rfl) pos ts).2
  have f := (paid_split x y (m := losses) (c := 0) (fun _ => rfl) pos ts).2
  simp only [U,H,prepared,ts,initial,id_eq,Nat.mul_zero,Nat.mul_one] at *
  omega
end Audit.Repair
