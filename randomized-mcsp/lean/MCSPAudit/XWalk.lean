import MCSPAudit.XBias
namespace Audit.X7
open Packing Col
def mask (es : Row) : Bits := fun i => coeff i es
def Dist (ids : Row) (r : Nat) (vs : Rows) :=
  ∀ x, Short ids r x → ∃ v ∈ vs, parity x v = true

theorem transpose (es v : Row) : parity (mask es) v = parity (mask v) es := by
  induction es with
  | nil =>
    have z : ∀ t, parity (mask []) t = false := by
      intro t; induction t <;> simp_all [mask,coeff,parity]
    exact z v
  | cons i es ih =>
    have e : mask (i::es) = Col.flip (mask es) i := by
      funext k
      simp only [mask,coeff,parity,Col.flip]
      rw [Bool.xor_comm,show (k == i) = (i == k) by apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact eq_comm]
    rw [e,flip_parity,ih,parity,Bool.xor_comm]; rfl

theorem small_mask (ids es : Row) (nd : ids.Nodup) : weight ids (mask es) ≤ es.length := by
  rw [weight,List.countP_eq_length_filter]
  exact incl (nd.filter _) (fun _ hi => coeff_mem (List.mem_filter.mp hi).2)

theorem force_zero {ids r vs} (nd : List.Nodup ids) (far : Dist ids r vs)
    {es : Row} (sub : es ⊆ ids) (len : es.length ≤ r)
    (h : ∀ v ∈ vs, parity (mask v) es = false) (i : Nat) : mask es i = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨v,hv,b⟩ := far (mask es)
    ⟨fun _ hi => sub (coeff_mem hi),⟨i,sub (coeff_mem e),e⟩,Nat.le_trans (small_mask ids es nd) len⟩
  rw [transpose,h v hv] at b; contradiction

structure Edge (ids : Row) (vs : Rows) (a b : Row) (i : Nat) : Prop where
  mem : i ∈ ids
  ne : a ≠ b
  left : a ∈ vs
  right : b ∈ vs
  ends : ∀ v ∈ vs, mask v i = ((a == v) ^^ (b == v))

inductive Walk (ids : Row) (vs : Rows) : Row → Row → Row → Prop
  | nil (a) : Walk ids vs a a []
  | step {a b z i es} : Edge ids vs a b i → Walk ids vs b z es →
      es.head? ≠ some i → Walk ids vs a z (i::es)

variable {ids : Row} {vs : Rows} {r : Nat} {a b z es : Row} {i : Nat}
theorem Edge.start (e : Edge ids vs a b i) : mask a i = true := by
  rw [e.ends a e.left]; simp [beq_eq_false_iff_ne.mpr e.ne.symm]
theorem Edge.stop (e : Edge ids vs a b i) : mask b i = true := by
  rw [e.ends b e.right]; simp [beq_eq_false_iff_ne.mpr e.ne]

theorem path (p : Walk ids vs a z es) : es ⊆ ids ∧
    ∀ v ∈ vs, parity (mask v) es = ((a == v) ^^ (z == v)) := by
  induction p with
  | nil => exact ⟨by simp,fun _ _ => by simp [parity]⟩
  | @step a b z i t e _ _ ih =>
    refine ⟨List.cons_subset.mpr ⟨e.mem,ih.1⟩,?_⟩
    intro v hv
    rw [parity,e.ends v hv,ih.2 v hv]
    cases a == v <;> cases b == v <;> cases z == v <;> decide

theorem hit (p : Walk ids vs b z es) (v : Row) (ne : b ≠ v) (hv : v ∈ vs)
    (touch : ∃ i ∈ es, mask v i = true) :
    ∃ t, Walk ids vs b v t ∧ t.length ≤ es.length ∧ t.head? = es.head? ∧ t ⊆ es := by
  induction p with
  | nil => simp at touch
  | @step a b z i t e _ skip ih =>
    by_cases h : b = v
    · subst b; exact ⟨[i],.step e (.nil _) (by simp),by simp,rfl,by simp⟩
    obtain ⟨k,hk,q⟩ := touch
    have hn : k ≠ i := by
      intro eq; subst k
      rw [e.ends v hv,beq_eq_false_iff_ne.mpr ne,beq_eq_false_iff_ne.mpr h] at q
      contradiction
    obtain ⟨l,w,u,d,sub⟩ := ih h ⟨k,(List.mem_cons.mp hk).resolve_left hn,q⟩
    exact ⟨i::l,.step e w (by rwa [d]),by simpa using u,rfl,List.cons_subset_cons _ sub⟩

theorem clean (nd : ids.Nodup) (far : Dist ids r vs) (p : Walk ids vs a z es)
    (len : es.length ≤ r) :
    ∀ i ∈ es, mask a i = true → es.head? = some i := by
  induction p with
  | nil => simp
  | @step a b z i t e w skip ih =>
    rw [List.length_cons] at len
    intro k hk q
    rcases List.mem_cons.mp hk with rfl|m
    · rfl
    exfalso
    obtain ⟨l,y,u,_,su⟩ := hit w a e.ne.symm e.left ⟨k,m,q⟩
    have no : i ∉ t := fun hi => skip (ih (by omega) i hi e.stop)
    have noL : i ∉ l := fun il => no (su il)
    have d := path y
    have f := force_zero nd far (List.cons_subset.mpr ⟨e.mem,d.1⟩)
      (by rw [List.length_cons]; omega) (by
        intro v hv
        rw [parity,e.ends v hv,d.2 v hv,Bool.xor_comm (b == v)]
        simp) i
    have fl : coeff i l = false := Bool.eq_false_iff.mpr (fun h => noL (coeff_mem h))
    change ((i == i) ^^ coeff i l) = false at f
    simp [fl] at f
end Audit.X7
