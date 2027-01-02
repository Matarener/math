import MCSPAudit.Register
import MCSPAudit.Final
/-! Richness on each fixed piece follows from coordinate coverage on at
most 2B leaves, without quantifying over all natural-numbered registers. -/
namespace Audit.Cut
open Guards Program Classical

def coords : Raw → List Nat
  | .reg j => [j]
  | .stop b => match b.guess with
    | none => []
    | some w => [w.src]
  | .node _ _ l r => coords l ++ coords r

theorem leaves (t : Raw) : (coords t).length ≤ t.tags.length + 1 := by
  induction t with
  | reg => exact Nat.le_refl _
  | stop b => cases h : b.guess <;> simp [coords,h,Raw.tags]
  | node i g l r il ir => simp only [coords,Raw.tags,List.length_cons,List.length_append]; omega

def EqOn (x y : Bits) (js : List Nat) := ∀ i ∈ js, x i = y i

theorem eq_cat (x y : Bits) (is js : List Nat) :
    EqOn x y (is ++ js) ↔ EqOn x y is ∧ EqOn x y js := by
  simp only [EqOn,List.mem_append,or_imp,forall_and]

theorem raw_local (z x y : Bits) (t : Raw) (e : EqOn x y (coords t)) :
    t.eval z x x = t.eval z y y := by
  induction t with
  | reg i => exact e i List.mem_cons_self
  | stop b =>
    cases h : b.guess with
    | none => simp [Raw.eval,Link.val,h]
    | some w =>
      have h0 := e w.src (by simp [coords,h])
      simp [Raw.eval,Link.val,h,Wire.read,h0]
  | node i g l r il ir =>
    obtain ⟨hl,hr⟩ := (eq_cat x y (coords l) (coords r)).mp e
    simp only [Raw.eval,il hl,ir hr]

theorem side_local (x y : Bits) (t : Raw) (s : Bool) (e : EqOn x y (coords t)) :
    (signed (fixedSide t) s).eval x = (signed (fixedSide t) s).eval y := by
  rw [signed_val,signed_val]
  unfold fixedSide
  split
  next h =>
    obtain ⟨z,hz⟩ := h.choose_spec
    have h1 := (faithful z t).2.2 x
    have h2 := (faithful z t).2.2 y
    rw [hz,View.eval] at h1 h2
    rw [h1,h2,raw_local z x y t e]
  next => simp [Side.eval,Side.row,parity]

def same (x y : Bits) (h : Tests) := ∀ s ∈ h, s.eval x = s.eval y

theorem more_same {x y : Bits} {h : Tests} (k : Bool) (s : Side)
    (hs : s.eval x = s.eval y) (e : same x y h) : same x y (down k s h) := by
  cases k
  · exact e
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hs
    · exact e a ha

theorem local_slots (x y : Bits) (t : Raw) (h : Tests)
    (e : EqOn x y (coords t)) (a : same x y h) :
    ∀ z ∈ slots t h, same x y (before none z) := by
  induction t generalizing h with
  | reg | stop => simp [slots]
  | node i g l r il ir =>
    obtain ⟨hl,hr⟩ := (eq_cat x y (coords l) (coords r)).mp e
    intro z hz
    simp only [slots,List.mem_append] at hz
    rcases hz with (hz|hz)|hz
    · cases k : g.isAnd <;> simp [own,k] at hz
      rw [hz,read_frames]
      exact a
    · exact il _ hl (more_same _ _ (side_local x y r _ hr) a) z hz
    · exact ir _ hr (more_same _ _ (side_local x y l _ hl) a) z hz

def Realizes (Ω : List Bits) (ts : Grove) (B : Nat) :=
  ∀ js : List Nat, js ⊆ ts.flatMap (fun p => coords p.1) → js.length ≤ 2*B →
    ∀ x : Bits, ∃ y ∈ Ω, EqOn x y js

theorem rich_pool (Ω : List Bits) (ts : Grove) (B : Nat)
    (bound : Bounded B ts) (realize : Realizes Ω ts B) :
    ∀ z ∈ pool ts, Rich Ω (before none z) := by
  intro z hz x
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hz
  have sub : coords p.1 ⊆ ts.flatMap (fun q => coords q.1) :=
    fun _ hi => List.mem_flatMap.mpr ⟨p,hp,hi⟩
  have le := leaves p.1
  have := bound p hp
  obtain ⟨y,hy,e⟩ := realize _ sub (by omega) x
  exact ⟨y,hy,local_slots x y p.1 [] e (by simp [same]) z mem⟩

/-- All extra payments across the entire sample, directly for the generated
forest. No assumption about charge probabilities, routes or slot counts. -/
theorem tail_bound (Ω : List Bits) (o : Wire) (p : List Op) (adv : Advice)
    {B : Nat} (pos : 0 < B) (hu : Uniform Ω)
    (realize : Realizes Ω (prepared o p adv B) B) :
    16 * total Ω (fun x => Forest.extra (reduced o p adv B x) topDown x) ≤
      Ω.length * ands p := by
  let ts := prepared o p adv B
  have rich := rich_pool Ω ts B (size_cuts o p adv pos).1 realize
  let gs := (pool ts).map (ticket Ω)
  have ok : ∀ g ∈ gs, Eligible Ω g := by
    intro g hg
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hg
    exact automatic Ω z
  have n : gs.length = ands p := by
    rw [show gs = (pool ts).map (ticket Ω) from rfl,List.length_map]
    exact slot_count o p adv pos
  have high := all_gates hu gs ok
  rw [n] at high
  have low := sum_bound Ω (fun x => Forest.extra (reduced o p adv B x) topDown x)
    (charges gs) 0 1 (by
      intro x _
      obtain ⟨ls,perm,fit⟩ := reduced_route o p adv pos x
      have bound := Guards.valid x (reduced o p adv B x)
      have h := pay x Ω fit bound.2 (fun z hz => rich z (perm.mem_iff.mp hz))
      have eq := (perm.map (ticket Ω)).countP_eq (fun g => g.charged x)
      unfold charges at *
      rw [eq] at h
      simpa only [Nat.one_mul,Nat.zero_add] using Nat.le_trans bound.1 h)
  simp only [Nat.mul_zero,Nat.zero_add,Nat.one_mul] at low
  exact Nat.le_trans (Nat.mul_le_mul_left _ low) high
end Audit.Cut
