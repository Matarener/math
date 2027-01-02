import MCSPAudit.INetwork
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

theorem diagonal (p : Prog) (x : Bits) :
    binOut p x x = 0 ∧ O11.losses p x x = 0 := by
  induction p generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons g p ih =>
    cases g with
    | bin g =>
      have h := ih (step g x)
      simp [binOut,O11.losses,inc,lost,diff,h,show tick (.bin g) = step g from rfl]
    | ask q => simpa [binOut,O11.losses,inc] using ih (tick (.ask q) x)

theorem pair_bound {U t} (o : Wire) (p : Prog) (x y : Bits) (ids P : Row) (A : List Bits)
    (R b s n : Nat) (nd : ids.Nodup) (dom : ∀ i, x i ≠ y i → i ∈ ids)
    (hx : x ∈ A) (hy : y ∈ A) (ax : eval o p x = true) (ay : eval o p y = true)
    (loc : ShortLocal A ids P R (fun z => eval o p z = true))
    (cap : A.length < 2^(b+1)) (sq : 2*(S p + n)*b < (s+1)*(s+1))
    (tr : Tracks U t p id []) (wn : width t p ≤ n)
    (ux : U x) (uy : U y) (closed : ∀ c d, U (mix c d id x y)) :
    2*dist ids x y + binOut p x y + O11.losses p x y ≤
      binPins p x y + 2*n + K ids.length P.length R b s := by
  let v := changed ids x y
  have hv : domain x y id v := by
    intro i h; exact List.mem_filter.mpr ⟨dom _ h,by simp [h]⟩
  by_cases e : x = y
  · subst y
    have dz : dist ids x x = 0 := by simp [dist]
    simp [dz,(diagonal p x).1,(diagonal p x).2]
  have ex : ∃ i, x i ≠ y i := by
    apply byContradiction
    exact fun h => e (funext (fun i => byContradiction (fun ne => h ⟨i,ne⟩)))
  obtain ⟨i,hi⟩ := ex
  obtain ⟨w,rs,m⟩ := network tr ux uy (hv i hi) (nd.filter _) hv (ay.trans ax.symm)
  obtain ⟨xs,ys,a,b1,lo⟩ := packing w m.nd rs
  have restrict {c ms} (q : Pack w rs c ms) : Pack v rs c ms := by
    refine ⟨q.sep,q.good,?_⟩
    intro d hd
    apply Classical.byContradiction
    intro nh
    have e : vanishes d v := by
      intro i hi
      exact Bool.eq_false_iff.mpr (fun h => nh ⟨i,hi,h⟩)
    obtain ⟨i,hi,h⟩ := q.hit d hd
    exact Bool.noConfusion ((m.rooted c d (q.good d hd) e i hi).symm.trans h)

  have bound (c : Bool) (us : List Bits) (pk : Pack (changed ids x y) rs c us) :
      us.length ≤ ids.length/(R+1) + P.length + b + s := by
    apply corner_bound x y ids P A R b (S p + n) s (fun z => eval o p z = true)
      rs c us dom pk (Nat.le_trans m.count (Nat.add_le_add (Nat.le_refl _) wn)) _ loc (fun d hd => (m.project c d _ (closed c d) hd rfl (by simp)).trans ax) cap sq
    cases c
    · exact hx
    · exact hy

  have r := bound _ _ (restrict a)
  have l := bound _ _ (restrict b1)
  have len := m.len
  have cost := m.cost
  have : dist ids x y = v.length := List.countP_eq_length_filter
  simp only [id_eq] at len cost
  unfold K; omega

end Audit.IR
