import MCSPAudit.Spectrum
namespace Audit.Spec
open Packing Program Repair Cut

def wt (o : Wire) (g : Op) (p : List Op) := consumers o g.dst p - 1
def count (o : Wire) : List Op → Nat
  | [] => 0
  | g::p => wt o g p + count o p
def gd (o : Wire) : List Op → Bits → Bits → Nat
  | [],_,_ => 0
  | g::p,x,y => wt o g p * diff (out g x) (out g y) + gd o p (step g x) (step g y)

theorem rewrite_count (g : Op) (us : List Nat) (x y : Bits) :
    (unusedBy g.dst us).length + us.count g.dst = us.length ∧
    dist us (step g x) (step g y) = dist (unusedBy g.dst us) x y +
      us.count g.dst * diff (out g x) (out g y) := by
  induction us with
  | nil => simp [dist,unusedBy]
  | cons j us ih =>
    rw [dist_cons,List.count_cons,List.length_cons]
    by_cases hj : j = g.dst
    · have a : unusedBy g.dst (j::us) = unusedBy g.dst us := by simp [unusedBy,hj]
      have b (x : Bits) : step g x j = out g x := by
        change write x g.dst (out g x) j = _
        simp [write,hj]
      rw [a,b,b,ih.2,if_pos (by simp [hj]),Nat.add_mul,Nat.one_mul]
      omega
    · have a : unusedBy g.dst (j::us) = j::unusedBy g.dst us := by simp [unusedBy,hj]
      have b (x : Bits) : step g x j = x j := by simp [step,write,hj]
      rw [a,b,b,ih.2,dist_cons,List.length_cons,if_neg (by simp [hj])]
      simp only [Nat.add_zero]
      omega

theorem physical (o : Wire) (p : List Op) (live : Live o p) (x y : Bits) :
    (demand o p).length + count o p = p.length+1 ∧
    incidence p x y + diff (run o p x) (run o p y) =
      changes p x y + dist (demand o p) x y + gd o p x y := by
  induction p generalizing x y with
  | nil =>
    have aux : ∀ a b s : Bool, diff (a ^^ s) (b ^^ s) = diff a b := by decide
    simp [run,Wire.read,aux,incidence,changes,demand,dist,gd,count]
    cases x o.src <;> cases y o.src <;> decide
  | cons g p ih =>
    obtain ⟨len,e⟩ := ih live.2 (step g x) (step g y)
    obtain ⟨a,b⟩ := rewrite_count g (demand o p) x y
    have k : (demand o p).count g.dst = wt o g p + 1 := by
      rw [read_count,wt]; have := live.1; omega
    rw [k] at a b
    rw [b,Nat.add_mul,Nat.one_mul] at e
    rw [demand,List.length_cons,List.length_cons,List.length_cons,count,incidence,
        run,run,changes,dist_cons,dist_cons,costIn,gd]
    omega

theorem weighted_inputs (Ω : List Bits) (ns : Noise) (t : List Nat) :
    joint Ω ns (fun x y => (dist t x y : Int)) = sm t (fun i => cost Ω ns (raw i)) := by
  induction t with
  | nil => simp [joint,dist,konst]
  | cons j t ih =>
    rw [sc,← ih]
    unfold cost joint
    simp only [dist_cons,Int.natCast_add,sa,raw]

theorem D_lower {Ω A o p ids P R b} (h : Sample Ω A o p ids P R b) :
    ∃ r : List Nat, ids.length + r.length + count o p = p.length+1 ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, dist ids x y ≤
      dist r x y + gd o p x y + lossK p.length ids.length P.length R b := by
  obtain ⟨r,pr⟩ := reserve ids (demand o p) h.nd (by
    intro i hi; apply List.count_pos_iff.mp; rw [read_count]; exact h.used i hi)
  have len := pr.length_eq
  rw [List.length_append] at len
  refine ⟨r,by have := (physical o p h.live (fun _ => false) (fun _ => false)).1; omega,?_⟩
  intro x hx y hy
  have a := pair_bound o p x y ids P A R b _ h.nd (h.dom x hx y hy) (h.sub hx) (h.sub hy)
    (h.accept _ hx) (h.accept _ hy) h.nearby h.cap (root_bounds _).2
  have q := (physical o p h.live x y).2
  have d : dist (ids ++ r) x y = dist ids x y + dist r x y := List.countP_append
  rw [h.accept x hx,h.accept y hy,show diff true true = 0 by rfl,dist_perm pr,d] at q
  unfold lossK
  omega
end Audit.Spec
