import MCSPAudit.IExample
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

theorem all_to_rank {U W B p s l} (a : AllRank U W B p s) :
    RankOn U W B p s l := by
  induction p generalizing s l with
  | nil => trivial
  | cons g p ih =>
    cases g with
    | bin g => exact ih a
    | ask q => exact ⟨.inr ⟨a.1.1,default_width q a.1.2⟩,ih a.2⟩

/-- One and the same list of informative queries is used in all three
arguments. The equality for pins explicitly retains the fan-out term. -/
theorem joint {U W basis p} (a : AllRank U W basis p id)
    (o : Wire) (x y : Bits) (ids P : Row) (Y : List Bits)
    (R b s r F j : Nat) (nd : ids.Nodup) (dom : ∀ i, x i ≠ y i → i ∈ ids)
    (hx : x ∈ Y) (hy : y ∈ Y) (ax : eval o p x = true) (ay : eval o p y = true)
    (loc : ShortLocal Y ids P R (fun z => eval o p z = true)) (cap : Y.length < 2^(b+1))
    (sq : 2*(S p + W*countNew U p id [])*b < (s+1)*(s+1))
    (ux : U x) (uy : U y) (closed : ∀ c d, U (mix c d id x y))
    (witness : ∀ d, X7.Short ids r d → ∃ v, U v ∧ U (add v d) ∧ eval o p (add v d) ≠ eval o p v)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < F^j) (pos : 1 ≤ F) :
    let m := countNew U p id []
    ∃ t : Tap, Tracks U t p id [] ∧ width t p ≤ W*m ∧ m ≤ basis.length ∧
      2*dist ids x y + binOut p x y + O11.losses p x y ≤
        binPins p x y + 2*(W*m) + K ids.length P.length R b s ∧
      X7.Bound ids.length (X p) (2*O11.A p+width t p+1) r F ∧
      ∀ (w : Guesses) (B : Nat), 0 < B →
        let ts := grove t o w p 0 0 id
        let ps := splitAll B ts
        let H := ps.length-ts.length
        B*H ≤ S p ∧
        excepts.sum x x x x ps = width t p+1+H ∧
        Repair.pins.sum x x x x ps = fixedLeaves t o w p 0 0 id+H ∧
        (inventory ps).Perm (source (ordinary p) 0) ∧
        ∀ z, U z → (∀ part ∈ prune x (forest x ps), part.holds x z) →
          eval o p z = eval o p x := by
  obtain ⟨t,tr⟩ := tracking U p id []
  have v := traffic a tr
  exact ⟨t,tr,v,new_le_rank a,IR.pair_bound o p x y ids P Y R b s _ nd dom hx hy ax ay loc cap
    sq tr v ux uy closed,xor_traffic o p nd tr witness hr le big pos,
    fun w _ h => affine tr o w h x ux⟩

end Audit.IR
