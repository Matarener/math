import MCSPAudit.YCompile
namespace Audit.Anchor
open Program Cut Packing Repair O11 IR X7 Comp Classical
noncomputable section

def start (ids P : Row) : State :=
  let s := fun i => if i ∈ ids then raw i else blank
  ⟨s,P.map s,0,0⟩

theorem initialized (ids P : Row) : Ready ids (start ids P) (Base ids) := by
  have v : ∀ i, Base ids ((start ids P).f i) := by
    intro i
    simp only [start]
    split
    · exact .inr ⟨i,by assumption,rfl⟩
    · exact .inl rfl
  refine ⟨fun _ h => h,fun _ h => base_linear h,v,?_⟩
  intro f hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  exact v i

def stats (ids P : Row) (t : Tap) (p : Prog) (x : Bits) := walk t p x (start ids P)
def Separates (ids P : Row) (r : Nat) (o : Wire) (p : Prog) (x : Bits) :=
  ∀ d, Short ids r d → (∀ i ∈ P, d i = false) → eval o p (add x d) ≠ eval o p x

variable {ids P : Row} {t : Tap} {o : Wire} {p : Prog} {x : Bits} {r j G V T : Nat}
theorem counts (ids P t p x) :
    let w := stats ids P t p x
    w.rows.length = P.length + width t p + w.B ∧ w.B ≤ O11.A p ∧ w.C ≤ O11.X p := by
  have h := meter t p x (start ids P)
  dsimp only [stats] at *
  simpa [start] using h

theorem bound (nd : ids.Nodup) (tr : Tracks (supported ids) t p id [])
    (hx : supported ids x) (sep : Separates ids P r o p x)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < G^j) (pos : 1 ≤ G) :
    let w := stats ids P t p x
    X7.Bound ids.length w.C (P.length + width t p + w.B + 1) r G := by
  let w := stats ids P t p x
  obtain ⟨n,e,can,lin⟩ := compile nd (initialized ids P) o t p x
  have far : Far ids r (finish o w) := by
    intro d hd z
    have eq (i : Nat) : (start ids P).f i d = d i := by
      simp only [start]
      split
      · rfl
      next h => exact (Bool.eq_false_iff.mpr (fun a => h (hd.1 i a))).symm
    have quiet : ∀ i ∈ P, d i = false := by
      intro i hi
      rw [← eq]
      exact z _ (List.mem_append_left _ (sub t p x (start ids P) (List.mem_map_of_mem hi)))
    exact sep d hd quiet (sound tr o hx (Sampling.add_valid hx hd.1) (by simp)
      (z := start ids P) (fun i => by simp [eq i]) z)
  have v := xor_lemma nd can lin far hr le big pos
  have l : (finish o w).length = P.length + width t p + w.B + 1 := by
    simp [finish,w,(counts ids P t p x).1]
  have c : w.C = n := e.trans (Nat.zero_add _)
  change X7.Bound ids.length n (finish o w).length r G at v
  rw [l,← c] at v
  exact v

theorem gap (nd : ids.Nodup) (tr : Tracks (supported ids) t p id [])
    (hx : supported ids x) (sep : Separates ids P r o p x)
    (hr : 2 ≤ r) (le : 2*j ≤ r) (big : ids.length < G^j) (pos : 1 ≤ G)
    (trial : Direct ids.length T V r G) :
    let w := stats ids P t p x
    4*(2*ids.length+T)+9*V < 4*w.C + 9*(P.length+width t p+w.B) := by
  have a := obstruction trial (bound nd tr hx sep hr le big pos)
  dsimp only
  omega

end
end Audit.Anchor
