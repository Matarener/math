import MCSPAudit.CodeSpan
namespace Audit.C8
open Spec Spec.Test Packing
variable {α β : Type} {ids : Row} {inputs Ω : List Bits} {js : List Column}

structure SampleSpace (Ω : List Bits) (ids : Row) (js : List Column) (inputs : List Bits) : Prop where
  uniform : Guards.Uniform Ω
  pos : 0 < Ω.length
  nd : ids.Nodup
  addresses : ∀ z : Signal, ∃ i ∈ ids, ∀ x ∈ inputs, z x = x i
  span : ∀ x ∈ Ω, ∀ y ∈ Ω, Span ids js (Program.add x y)
  closed : ∀ x ∈ Ω, ∀ v, Span ids js v → Program.add x v ∈ Ω
  chars : ∃ rest, Table Ω (basis ids rest) ∧ ∀ f ∈ rest, Linear f

theorem from_code {A : Grid α} {v : α → Column} {B : Grid β} {E : Code α β} {d : Nat}
    (h : Ready ids inputs A v) (dist : Apart B.pts (image E) d) (pos : 0 < d)
    (le : d ≤ B.pts.length) (s : SampleSpace Ω ids (columns B E v) inputs) :
    Data Ω ids (columns B E v) d := by
  obtain ⟨rest,t,lin⟩ := s.chars
  have gen : Generator Ω ids (columns B E v) inputs :=
    ⟨s.addresses, fun x hx y hy => span_built h B E (s.span x hx y hy)⟩
  refine certificate (square_code dist ids v) gen s.nd s.uniform s.pos ?_ (by omega) ?_ t lin
  · intro j hj p _
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil Ω (List.ne_nil_of_length_pos s.pos)
    exact ⟨x,hx,s.closed _ hx _ (noise_span hj p)⟩
  · simpa [mass,columns] using le

variable {m h K M d : Nat} {B : Grid β} {E : Code (Fin m) β} {v : Fin m → Column}

theorem coupling (f : Fast m h K M B E d) (a : Ready ids inputs (finGrid m) v)
    (s : SampleSpace Ω ids (columns B E v) inputs) :
    Spectrum Ω ids (noise ids (columns B E v)) (48*(d:Int)) :=
  test_spectrum (from_code a f.apart f.pos f.le s)

theorem spectral_gap (f : Fast m h K M B E d) (a : Ready ids inputs (finGrid m) v)
    (s : SampleSpace Ω ids (columns B E v) inputs) (g : Signal) :
    let ns := noise ids (columns B E v)
    3*mass ns*(mass Ω^2-energy ids (coef Ω g)) ≤
      4*(M^h : Nat)*(mass ns*mass Ω^2+2*mass Ω*corr Ω ns g) := by
  let ns := noise ids (columns B E v)
  have p : 0 < mass ns := (coupling f a s).positive
  have q : mass ns ≤ 64*((M^h : Nat):Int)*d := by
    rw [show mass ns = _ from noise_size ids (columns B E v),mass,columns,List.length_map]
    have z := Int.ofNat_le.mpr f.relative
    rw [Int.natCast_mul] at z
    rw [Int.mul_assoc]
    omega
  have t := spectral (coupling f a s) g
  let r := mass Ω^2-energy ids (coef Ω g)
  let u := mass ns*mass Ω^2+2*mass Ω*corr Ω ns g
  change 48*(d:Int)*r ≤ u at t
  change 3*mass ns*r ≤ 4*((M^h:Nat):Int)*u
  have lo : 0 ≤ r := by
    obtain ⟨rest,t,_⟩ := s.chars
    have e := parseval t g
    rw [split_energy] at e
    have q0 : 0 ≤ sm rest (fun c => Spec.dot Ω g c ^ 2) := nn _ (fun c _ => sq _)
    unfold r; omega
  have b := Int.mul_le_mul_of_nonneg_right q lo
  have c := Int.mul_le_mul_of_nonneg_left t (show (0:Int) ≤ ((M^h:Nat):Int) by omega)
  grind

theorem repair_cost {A : List Bits} {o : Program.Wire} {p : List Program.Op}
    {P : Row} {R b width : Nat} (f : Fast m h K M B E d) (a : Ready ids inputs (finGrid m) v)
    (s : SampleSpace Ω ids (columns B E v) inputs)
    (live : Sample Ω A o p ids P R b) (ne : ids ≠ []) (pr : projects Ω ids width)
    (big : 6 ≤ width) :
    let τ := slack p.length ids.length (lossK p.length ids.length P.length R b)
    ∃ w : Repair.Guesses, (∀ j, (w j).src ∈ ids) ∧
      (total Ω (Repair.U o p w) : Int) ≤ 26 * ((M^h:Nat):Int)*mass Ω * τ := by
  have data := from_code a f.apart f.pos f.le s
  obtain ⟨w,ok,z⟩ := test_errors live data ne pr big
  refine ⟨w,ok,Int.le_of_mul_le_mul_left (Int.le_trans z ?_) (by have := f.pos; omega)⟩
  have q : mass (columns B E v) ≤ ((M^h:Nat):Int)*d := by
    simpa [mass,columns] using Int.ofNat_le.mpr f.relative
  have aux (t : Nat) : 26*mass Ω*mass (columns B E v)*t ≤
      (d:Int)*(26*((M^h:Nat):Int)*mass Ω*t) := by
    have z := Int.mul_le_mul_of_nonneg_left q (show 0 ≤ mass Ω*(t:Int) by
      unfold mass; apply Int.mul_nonneg <;> omega)
    grind
  exact aux _
end Audit.C8
