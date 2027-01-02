import MCSPAudit.RRIntrinsic
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}

/-- Restrict the functions to a separating subalgebra. -/
structure Closed (A : Pointed β R) (S : R → Prop) : Prop where
  constants : ∀ c, S (A.con c)
  plus : ∀ x y, S x → S y → S (A.plus x y)
  times : ∀ x y, S x → S y → S (A.times x y)
  sep : ∀ i j : β, i ≠ j → ∃ f, S f ∧ A.ev f i ≠ A.ev f j

def restrict (A : Pointed β R) {S : R → Prop} (H : Closed A S) :
    Pointed β {f // S f} where
  plus x y := ⟨_,H.plus _ _ x.property y.property⟩
  times x y := ⟨_,H.times _ _ x.property y.property⟩
  con c := ⟨_,H.constants c⟩
  pole x := A.pole x.val
  cf x := A.cf x.val
  ev x := A.ev x.val
  c0 := A.c0
  cterm := A.cterm
  above x := A.above x.val
  leading x e := Subtype.ext (A.leading _ e)
  cf_add x y := A.cf_add x.val y.val
  cf_scale c x := A.cf_scale c x.val
  cancel x y := ⟨fun e => Subtype.ext ((A.cancel _ _).mp (congrArg Subtype.val e)),
    fun e => Subtype.ext ((A.cancel _ _).mpr (congrArg Subtype.val e))⟩
  back x y := Subtype.ext (A.back _ _)
  principal x y p q := A.principal x.val y.val (fun e => p (Subtype.ext e))
    (fun e => q (Subtype.ext e))
  absorbing f := ⟨Subtype.ext (A.absorbing f.val).1,Subtype.ext (A.absorbing f.val).2⟩
  domain f x y p e := Subtype.ext (A.domain f.val x.val y.val (fun k => p (Subtype.ext k))
    (congrArg Subtype.val e))
  ev_con := A.ev_con
  ev_add f h := A.ev_add f.val h.val
  ev_mul f h := A.ev_mul f.val h.val
  distinct i j h := by
    obtain ⟨f,p,q⟩ := H.sep _ _ h
    exact ⟨⟨f,p⟩,q⟩

end Audit.C8.RR
