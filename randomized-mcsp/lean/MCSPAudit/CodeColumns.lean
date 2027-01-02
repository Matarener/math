import MCSPAudit.CodeFamily
namespace Audit.C8
open Spec.Test
variable {α β : Type}

def col (E : Code α β) (v : α → Column) (j : β) : Column :=
  ⟨fun i => E.enc (fun t => (v t).a i) j, fun i => E.enc (fun t => (v t).b i) j⟩
def columns (B : Grid β) (E : Code α β) (v : α → Column) := B.pts.map (col E v)
def pull (f : β → Column) (C : Vec β → Prop) (x : Word) := C (fun j => x (f j))

theorem recover (E : Code α β) (v : α → Column) (i : α) : col E v (E.tap i) = v i := by
  simp [col,E.systematic]

theorem weight_map (l : List β) (f : β → Column) (x : Word) :
    weight (l.map f) x = ((l.countP (fun i => x (f i))) : Int) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold weight at ih ⊢
    rw [List.map_cons,Spec.sc,ih,List.countP_cons]
    cases x (f i) <;> simp <;> omega

theorem square_code {E : Code α β} {B : Grid β} {d : Nat}
    (h : Apart B.pts (image E) d) (ids : Row) (v : α → Column) :
    SquareCode ids (columns B E v) d (pull (col E v) (image E))
      (pull (col E v) (Square (image E))) := by
  have sp := image_space E
  refine ⟨⟨sp.zero,fun _ _ a b => sp.plus a b⟩,
    ⟨Square.zero,fun _ _ a b => Square.plus a b⟩,
    fun _ _ a b => Square.mul a b,?_,?_,?_⟩
  · exact fun i _ => ⟨fun j => (v j).a i,rfl⟩
  · exact fun i _ => ⟨fun j => (v j).b i,rfl⟩
  · rintro x sx ⟨j,hj,e⟩
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    rw [columns,weight_map]
    exact Int.ofNat_le.mpr (h _ sx ⟨k,e⟩)

theorem built_mono {ids : Row} {js ks : List Column} {inputs : List Bits} {x : Bits}
    (sub : js ⊆ ks) (a : Built ids js inputs x) : Built ids ks inputs x := by
  induction a with
  | unit => exact .unit
  | rawBit e => exact .rawBit e
  | xor _ _ u w => exact .xor u w
  | andGate m _ _ u w => exact .andGate (sub m) u w

theorem source_span (A : Grid α) (B : Grid β) (E : Code α β) (v : α → Column)
    {Ω ids inputs} (gen : Generator Ω ids (A.pts.map v) inputs) :
    Generator Ω ids (columns B E v) inputs := by
  have sub : A.pts.map v ⊆ columns B E v := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact List.mem_map.mpr ⟨_,B.full _,recover E v i⟩
  exact ⟨gen.addresses,fun x hx y hy => built_mono sub (gen.span x hx y hy)⟩
end Audit.C8
