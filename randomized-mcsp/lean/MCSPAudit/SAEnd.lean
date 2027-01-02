import MCSPAudit.SATranslate
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

variable {inputs tests : List Bits} {js : List Column} {s w d : Nat}

theorem restricted_freeze (t : Restricted Ω A tests ids P inputs js s R r b w d)
    (nd : ids.Nodup) (pos : 0 < w) (hr : 2 ≤ r)
    {support : Seed → Prop} {At : (Seed → Prop) → Nat → Prop}
    (law : ErrorLaw support At (budget ids.length (2^(b+1)) R r))
    (err : ∀ x, supported ids x → At (fun c => eval c x ≠ mcsp ids inputs s x) 1) :
    ∃ c, support c ∧ Ω.filter (eval c) = Ω ∧ Uniform (Ω.filter (eval c)) ∧
      Exact (Ω.filter (eval c)) ids w ∧
      Sample Ω A c.1 (core c.1 c.2) ids P R b ∧
      ∀ v, Short ids r v → ∃ x, eval c (add x v) ≠ eval c x := by
  have z := union_all (truth := mcsp ids inputs s) (ts := tests) law
    (fun x hx => err _ (t.validTests x hx))
  apply byContradiction
  intro bad
  apply law.proper _ _ t.size z
  intro c hc
  apply byContradiction
  intro h
  have good : c ∈ keep (mcsp ids inputs s) tests [c] :=
    kept.mpr ⟨by simp,fun x hx => byContradiction (fun q => h ⟨x,hx,q⟩)⟩
  obtain ⟨e,u,l,a⟩ := fixed good t.checks nd t.sub t.cap t.dom t.data.uniform t.proj pos hr
  exact bad ⟨c,hc,e,u,exact_patterns u (by rw [e]; exact t.proj),l,a⟩

end Audit.Sampling
