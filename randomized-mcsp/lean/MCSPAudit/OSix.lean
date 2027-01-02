import MCSPAudit.OThree
namespace Audit.O11
open Program Cut Packing Repair
open Guards
theorem slot_count11 (o : Wire) (p : Prog) (adv : Guesses) {B : Nat} (pos : 0 < B) :
    (pool (prepared11 o p adv B)).length = ands (ordinary p) := by
  let ts := prepared11 o p adv B
  have h := book_spec ts
  have hp := ((split_spec pos (initial11 o p adv)).perm.trans (O11.perm o adv p 0 0 id))
  rw [← h.1,List.length_map,← List.length_map (f := Prod.fst),h.2,List.length_map,
    ← List.countP_eq_length_filter]
  exact (hp.countP_eq _).trans (source_cost (ordinary p) 0).2

/-- Stronger than a numerical bound on the number of bills. A permutation
of the same static, numbered book supports ALL receipts together. -/
theorem distinct_charges11 (o : Wire) (p : Prog) (adv : Guesses) {B : Nat} (pos : 0 < B)
    (x : Bits) :
    ∃ bs : Book, bs.Perm (book (prepared11 o p adv B)) ∧
      (bs.map Prod.fst).Nodup ∧
      (bs.map Prod.fst).Perm (((source (ordinary p) 0).filter Prod.snd).map Prod.fst) ∧
      Fits x (receipts x (reduced11 o p adv B x)) (bs.map Prod.snd) := by
  let ts := prepared11 o p adv B
  obtain ⟨ls,perm,fit⟩ := route x ts
  rw [← (book_spec ts).1] at perm
  obtain ⟨bs,q,e⟩ := relabel Prod.snd _ _ perm
  have pp := q.map Prod.fst
  rw [(book_spec ts).2] at pp
  have pn := pp.trans (((((split_spec pos (initial11 o p adv)).perm.trans (O11.perm o adv p 0 0 id))).filter Prod.snd).map Prod.fst)
  refine ⟨bs,q,pn.nodup_iff.mpr ?_,pn,?_⟩
  · apply (List.filter_sublist.map Prod.fst).nodup
    rw [numbers]
    exact List.nodup_range' 1
  · rw [reduced11,same_bills,e]
    exact fit

theorem reduced_route11 (o : Wire) (p : Prog) (adv : Guesses) {B : Nat} (pos : 0 < B)
    (x : Bits) : Cover x (receipts x (reduced11 o p adv B x)) (pool (prepared11 o p adv B)) := by
  obtain ⟨bs,q,_,_,fit⟩ := distinct_charges11 o p adv pos x
  have perm := q.map Prod.snd
  rw [(book_spec _).1] at perm
  exact ⟨_,perm,fit⟩

theorem tail_bound11 (Ω : List Bits) (o : Wire) (p : Prog) (adv : Guesses)
    {B : Nat} (pos : 0 < B) (hu : Uniform Ω)
    (realize : Realizes Ω (prepared11 o p adv B) B) :
    16 * total Ω (fun x => Forest.extra (reduced11 o p adv B x) topDown x) ≤
      Ω.length * ands (ordinary p) := by
  let ts := prepared11 o p adv B
  have rich := rich_pool Ω ts B (size_cuts11 o p adv pos).1 realize
  let gs := (pool ts).map (ticket Ω)
  have ok : ∀ g ∈ gs, Eligible Ω g := by
    intro g hg
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hg
    exact automatic Ω z
  have n : gs.length = ands (ordinary p) := by
    rw [show gs = (pool ts).map (ticket Ω) from rfl,List.length_map]
    exact slot_count11 o p adv pos
  have high := all_gates hu gs ok
  rw [n] at high
  have low := sum_bound Ω (fun x => Forest.extra (reduced11 o p adv B x) topDown x)
    (charges gs) 0 1 (by
      intro x _
      obtain ⟨ls,perm,fit⟩ := reduced_route11 o p adv pos x
      have bound := Guards.valid x (reduced11 o p adv B x)
      have h := pay x Ω fit bound.2 (fun z hz => rich z (perm.mem_iff.mp hz))
      have eq := (perm.map (ticket Ω)).countP_eq (fun g => g.charged x)
      unfold charges at *
      rw [eq] at h
      simpa only [Nat.one_mul,Nat.zero_add] using Nat.le_trans bound.1 h)
  simp only [Nat.mul_zero,Nat.zero_add,Nat.one_mul] at low
  exact Nat.le_trans (Nat.mul_le_mul_left _ low) high

theorem sectionSix11 (Ω A : List Bits) (ids : List Nat) (o : Wire) (prog : Prog)
    (w : Guesses) (B N p b τ : Nat)
    (live : O11.live o prog) (pos : 0 < B) (ne : 0 < Ω.length) (hu : Uniform Ω)
    (proj : Projections Ω (prepared11 o prog w B) B)
    (hl : 2*pairSum Ω (O11.losses prog) ≤ Ω.length*(Ω.length*τ))
    (sub : Ω ⊆ A) (correct : Local A ids (fun x => eval o prog x = true))
    (cap : A.length ≤ 2^b) (nd : ids.Nodup) (size : N ≤ ids.length + p)
    (accept : ∀ x ∈ Ω, eval o prog x = true) :
    7*(Ω.length*ands (ordinary prog)) + 16*(Ω.length*N) ≤
      8*(Ω.length*(S prog) + 2*(Ω.length*p + Ω.length*b) + 3*Ω.length +
          25*(Ω.length*H11 o prog w B) + 44*(Ω.length*τ) + 238*total Ω (U0 o prog w)) := by
  obtain ⟨marks0,cmp,hits0⟩ := three11 hu ne o prog w live pos proj τ hl
  have mk := sum_bound Ω (M11 o prog w B) (U0 o prog w) (H11 o prog w B + J11 o prog w B)
    2 (fun x _ => marks0 x)
  have tails := tail_bound11 Ω o prog w pos hu (realizes_of_width _ _ _ proj)
  have joint := add_up Ω N (ands (ordinary prog)) (S prog) p b (C11 o prog w B) (M11 o prog w B)
    (fun x => Forest.extra (reduced11 o prog w B x) topDown x) (by
      intro x hx
      have a := anchored11 o prog w pos A ids b correct cap nd x (sub hx) (accept x hx) topDown
      simp only [C11,M11]
      omega)
  rw [Nat.mul_add,Nat.mul_one] at cmp
  rw [Nat.mul_add] at mk
  omega


variable {Ω A : List Bits} {o : Wire} {prog : Prog} {ids P : List Nat} {R b : Nat}
theorem combined11 (h : Good Ω A o prog ids P R b) (r : 2 ≤ R) (w : Guesses) (B : Nat)
    (pos : 0 < B) (hu : Uniform Ω)
    (proj : Projections Ω (prepared11 o prog w B) B) :
    let k := penalty prog ids.length P.length R b
    let τ := slack (S prog+excess prog) ids.length k
    7*(Ω.length*ands (ordinary prog)) + 16*(Ω.length*ids.length) ≤
      8*(Ω.length*(S prog) + 2*(Ω.length*P.length + Ω.length*columnBits A.length b) + 3*Ω.length +
          25*(Ω.length*H11 o prog w B) + 44*(Ω.length*τ) + 238*total Ω (U0 o prog w)) := by
  have size : ids.length ≤ (free ids P).length + P.length := by
    rw [← List.length_append]
    apply Col.incl h.nd
    intro i hi
    by_cases e : i ∈ P <;> simp [free,hi,e]
  have cap : A.length ≤ 2^columnBits A.length b := by
    unfold columnBits
    split
    · assumption
    · exact Nat.le_of_lt h.cap
  exact sectionSix11 Ω A (free ids P) o prog w B ids.length P.length _ _ h.live pos h.pos hu proj
    (mean h).2 h.sub (short_local h.nearby h.nd r) cap (h.nd.filter _) size h.accept


open Spec (projects mass six_of_full)
open Spec.Test (Column Data test_spectrum noise_size)
variable {js : List Column} {D : Int} {p : Prog}
theorem spec_errors (s : Good Ω A o p ids P R b) (d : Data Ω ids js D)
    (ne : ids ≠ []) {r : Nat} (pr : projects Ω ids r) (big : 6 ≤ r) :
    let k := penalty p ids.length P.length R b
    let τ := slack (S p+excess p) ids.length k
    ∃ w : Guesses, (∀ j, (w j).src ∈ ids) ∧
      D*(total Ω (U0 o p w) : Int) ≤ 26*mass Ω*mass js*τ := by
  obtain ⟨w,hw,_,q⟩ := weighted_errors s (test_spectrum d) (six_of_full d.uniform pr big) ne
  rw [noise_size] at q
  refine ⟨w,hw,?_⟩
  dsimp only
  grind

theorem spec_six (s : Good Ω A o p ids P R b) (d : Data Ω ids js D)
    (ne : ids ≠ []) {B : Nat} (big : 3 ≤ B) (pr : projects Ω ids (2*B+1))
    (rad : 2 ≤ R)
    (addresses_ok : ∀ w : Guesses, (∀ j, (w j).src ∈ ids) →
      (prepared11 o p w B).flatMap addresses ⊆ ids) :
    let k := penalty p ids.length P.length R b
    let τ := slack (S p+excess p) ids.length k
    ∃ w : Guesses, (∀ j, (w j).src ∈ ids) ∧
      D*(total Ω (U0 o p w) : Int) ≤ 26*mass Ω*mass js*τ ∧
      D*(7*(Ω.length*ands (ordinary p) : Nat) + 16*(Ω.length*ids.length : Nat)) ≤
        8*(D*(Ω.length*(S p) + 2*(Ω.length*P.length + Ω.length*columnBits A.length b)
              + 3*Ω.length + 25*(Ω.length*H11 o p w B) + 44*(Ω.length*τ) : Nat) +
              6188*mass Ω*mass js*τ) := by
  obtain ⟨w,hw,u⟩ := spec_errors s d ne pr (by omega)
  have hp : Projections Ω (prepared11 o p w B) B :=
    fun t ht le => pr t (List.Subset.trans ht (addresses_ok w hw)) le
  have a := combined11 s rad w B (by omega) d.uniform hp
  have v := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr a) (Int.le_of_lt d.pos)
  refine ⟨w,hw,u,?_⟩
  dsimp only
  simp only [Int.natCast_add,Int.natCast_mul] at v ⊢
  grind


end Audit.O11
