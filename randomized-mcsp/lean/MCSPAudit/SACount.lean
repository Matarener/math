import MCSPAudit.SASerialize
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

def booleans := [false,true]
def four (a b c d : Bool) : Op2 :=
  fun x y => if x then (if y then a else b) else (if y then c else d)
def alphabet : List Token :=
  none :: booleans.flatMap (fun a => booleans.flatMap (fun b =>
    booleans.flatMap (fun c => booleans.map (fun d => some (four a b c d)))))

theorem tokens (x : Token) : x ∈ alphabet := by
  cases x with
  | none => exact List.mem_cons_self
  | some g =>
    have b (t) : t ∈ booleans := by cases t <;> simp [booleans]
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,b (g true true),
      List.mem_flatMap.mpr ⟨_,b (g true false),List.mem_flatMap.mpr
      ⟨_,b (g false true),List.mem_map.mpr ⟨_,b (g false false),?_⟩⟩⟩⟩)
    congr 1
    funext x y; cases x <;> cases y <;> rfl


def streams : Nat → Nat → List (List Token)
  | 0, _ => [[]]
  | l+1, s => [] :: ((streams l s).map (none :: ·) ++
      match s with
      | 0 => []
      | k+1 => alphabet.tail.flatMap (fun g => (streams l k).map (g :: ·)))

theorem listed {p : List Token} {l s : Nat} (len : p.length ≤ l)
    (gates : p.countP Option.isSome ≤ s) : p ∈ streams l s := by
  induction l generalizing p s with
  | zero => simp at len; simp [len,streams]
  | succ l ih =>
    cases p with
    | nil => rw [streams.eq_def]; exact List.mem_cons_self
    | cons g p =>
      rw [streams.eq_def]
      dsimp only
      apply List.mem_cons_of_mem
      apply List.mem_append.mpr
      cases g with
      | none => exact .inl (List.mem_map.mpr ⟨p,ih (by simpa using len) (by simpa using gates),rfl⟩)
      | some g =>
        cases s with
        | zero => simp at gates
        | succ k =>
          have m : some g ∈ alphabet.tail := (List.mem_cons.mp (tokens (some g))).resolve_left (by simp)
          exact .inr (List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr
            ⟨p,ih (by simpa using len) (by simpa using gates),rfl⟩⟩)

theorem streams_le (l s : Nat) : (streams l s).length < 2^(l+1)*16^s := by
  induction l generalizing s with
  | zero =>
    have := Nat.pow_pos (n := s) (by decide : 0 < 16)
    simp only [streams,List.length_cons,List.length_nil]; change 1 < 2 * 16^s; omega
  | succ l ih =>
    have q := ih s
    rw [streams.eq_def]
    dsimp only
    rw [List.length_cons,List.length_append,List.length_map,Nat.pow_succ' (m := 2) (n := l+1),Nat.mul_assoc]
    cases s with
    | zero => simp only [List.length_nil]; omega
    | succ k =>
      dsimp only
      rw [X7.flat_size alphabet.tail (fun g => (streams l k).map (g :: ·)) (streams l k).length (by simp),
        show alphabet.tail.length = 16 by rfl,Nat.pow_succ' (m := 16) (n := k),
        Nat.mul_left_comm (2^(l+1)) 16]
      rw [Nat.pow_succ' (m := 16) (n := k),Nat.mul_left_comm (2^(l+1)) 16] at q
      have := ih k
      omega

/-- One bounded index per leaf, including all references to shared gates. -/
def countBound (n s : Nat) :=
  (2^(2*s+2)*16^s) * volume (s+2*n+2) (s+1)

theorem count_mcsp {inputs : List Bits} {s : Nat} (d : A.Nodup)
    (sub : ∀ x ∈ A, mcsp ids inputs s x = true) :
    A.length ≤ countBound inputs.length s := by
  let n := s + (start inputs).length
  let ops := streams (2*s+1) s
  let refs := strings (List.range n) (s+1)
  let outputs := fun p : List Token => refs.map (fun v => clamp ids (unpack (start inputs) p v))
  have cover : A ⊆ ops.flatMap outputs := by
    intro x hx
    obtain ⟨p,v,a,b,g,h,e⟩ := description (of_decide_eq_true (sub x hx))
    have vmem : v ∈ refs := string_in (fun _ hi => List.mem_range.mpr (h _ hi)) b
    exact List.mem_flatMap.mpr ⟨p,listed a g,List.mem_map.mpr
      ⟨v,vmem,e⟩⟩
  have le := C8.fits d cover
  rw [X7.flat_size ops outputs refs.length (by simp [outputs])] at le
  have bound (N r : Nat) (p : 0 < N) :
      (strings (List.range N) r).length ≤ volume N r := by
    simpa using string_size (List.range N) (List.ne_nil_of_length_pos (by simpa)) r
  have size : n = s+2*inputs.length+2 := by simp [n,start]; omega
  unfold countBound
  rw [← size]
  exact Nat.le_trans le (Nat.mul_le_mul (Nat.le_of_lt (streams_le _ _)) (bound n _ (by omega)))

end Audit.Sampling
