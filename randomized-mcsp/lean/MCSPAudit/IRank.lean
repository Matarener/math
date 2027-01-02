import MCSPAudit.ISchedule
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

/-- XOR of a subset of generators, up to a constant bit on U.
The generators are arbitrary functions, not necessarily literals. -/
def combine (a b : Signal) : Signal := fun x => a x ^^ b x
def parityOf : List Signal → Signal
  | [] => fun _ => false
  | f::l => combine f (parityOf l)
def Span (U : Domain) (B : List Signal) (f : Signal) :=
  ∃ l, l.Sublist B ∧ Same U f (parityOf l)

def sums : List Signal → List Signal
  | [] => []
  | f::B => f :: (sums B ++ (sums B).map (combine f))

theorem sums_size (B : List Signal) : (sums B).length + 1 = 2^B.length := by
  induction B with
  | nil => rfl
  | cons a B ih =>
    rw [sums,List.length_cons,List.length_cons,List.length_append,List.length_map,Nat.pow_succ]
    omega

theorem sums_mem {a B : List Signal} (h : a.Sublist B) (ne : a ≠ []) :
    parityOf a ∈ sums B := by
  induction h with
  | slnil => contradiction
  | cons f h ih => exact List.mem_cons_of_mem f (List.mem_append_left _ (ih ne))
  | @cons₂ a B f h ih =>
    by_cases e : a = []
    · subst a
      have u : parityOf [f] = f := by funext x; simp [parityOf,combine]
      rw [u]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem f (List.mem_append_right _ (List.mem_map_of_mem (ih e)))

/-- Only a reply neither previously seen up to sign nor already a literal
of a current register needs a width and span witness. -/
def RankOn (U : Domain) (D : Nat) (B : List Signal) :
    Prog → Env → List Signal → Prop
  | [],_,_ => True
  | .bin g::p,s,l => RankOn U D B p (advance s (.bin g)) (signal s (.bin g)::l)
  | .ask q::p,s,l =>
    let f := signal s (.ask q)
    (Old U s l f ∨ (Span U B f ∧ Narrow U D s f)) ∧
    RankOn U D B p (advance s (.ask q)) (f::l)

theorem schedule_of_rank {U D B p s l} (h : RankOn U D B p s l) :
    Schedule U D (sums B) p s l := by
  induction p generalizing s l with
  | nil => trivial
  | cons g p ih =>
    cases g with
    | bin g => exact ih h
    | ask q =>
      refine ⟨?_,ih h.2⟩
      rcases h.1 with old|⟨⟨a,sub,eq⟩,nar⟩
      · exact .inl old
      by_cases e : a = []
      · subst a; exact .inl (.inr (.inr eq))
      · exact .inr ⟨⟨_,sums_mem sub e,eq⟩,nar⟩

end Audit.IR
