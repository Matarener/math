import MCSPAudit.RRLine
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}
namespace Line

open Spec Spec.Test

/-- General degree parameter for evaluation at all 512 finite points. -/
theorem line_code (a : Nat) (h : 17*a < 512) :
    ∃ (δ : Type) (B : Grid δ) (E : Code (Fin (9*(a+1))) δ),
      B.pts.length = 23040 ∧ Apart B.pts (image E) (512-17*a) ∧
      Cost E (23040*(9*(a+1))) := by
  obtain ⟨δ,B,C,size,sp,dim,d⟩ := binary projective_line 0 a (Nat.zero_le _) h
  obtain ⟨E,sub⟩ := systematic sp dim
  have s : B.pts.length = 23040 := size
  refine ⟨δ,B,E,s,apart_sub d ?_,?_⟩
  · rintro _ ⟨x,rfl⟩; exact sub x
  · have c := dense E (finGrid (9*(a+1))) B
    rw [s,show (finGrid (9*(a+1))).pts.length = 9*(a+1) from List.length_finRange] at c
    exact c

theorem fixed_code :
    ∃ (δ : Type) (B : Grid δ) (E : Code (Fin 153) δ),
      B.pts.length = 23040 ∧ Fast 153 1 76 96 B E 240 := by
  obtain ⟨δ,B,E,s,d,c⟩ := line_code 16 (by decide)
  refine ⟨δ,B,E,s,?_,by decide,?_,?_,d,153,by decide,by decide,by decide,?_⟩
  · rw [s]; decide
  · rw [s]; decide
  · rw [s]; decide
  · rw [s]; exact c

theorem line_spectrum :
    ∃ (δ : Type) (B : Grid δ) (E : Code (Fin 153) δ),
      B.pts.length = 23040 ∧ Fast 153 1 76 96 B E 240 ∧
      ∀ (v : Fin 153 → Column) (ids : Row) (inputs Ω : List Bits),
        Ready ids inputs (finGrid 153) v → SampleSpace Ω ids (columns B E v) inputs →
        Spectrum Ω ids (noise ids (columns B E v)) 11520 ∧
        ∀ u : Packing.Signal, let ns := noise ids (columns B E v)
          3*mass ns*(mass Ω^2-energy ids (coef Ω u)) ≤
          384*(mass ns*mass Ω^2+2*mass Ω*corr Ω ns u) := by
  obtain ⟨δ,B,E,s,f⟩ := fixed_code
  exact ⟨δ,B,E,s,f,fun _ _ _ _ p q => ⟨coupling f p q,spectral_gap f p q⟩⟩

theorem line_tensor {m h : Nat} (pos : 1 ≤ h) (fit : m ≤ 153^h) :
    ∃ (δ : Type) (B : Grid δ) (E : Code (Fin m) δ),
      B.pts.length = 23040^h ∧ Apart B.pts (image E) (240^h) ∧
      Cost E (h*153*23040^h) := by
  obtain ⟨δ,B,E,s,f⟩ := fixed_code
  rw [← s]
  exact array E B f.apart (by omega) pos fit

end Line
end Audit.C8.RR
