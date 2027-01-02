import MCSPAudit.CodeGap
namespace Audit.C8.Inner
open Classical

abbrev Symbol := Vec (Fin 9)
abbrev Block := Vec (Fin 45)

/-- The diagonal coordinates are followed by all 36 pair sums. -/
def pairs : List (Fin 9 × Fin 9) :=
  [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),
   (3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),
   (3,6),(4,6),(5,6),(0,7),(1,7),(2,7),(3,7),(4,7),(5,7),
   (6,7),(0,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8),(7,8)]
theorem table_ok :
    pairs.length = 36 ∧ pairs.Nodup ∧
    ∀ i j : Fin 9, (i,j) ∈ pairs ↔ i < j := by decide

def phi (x : Symbol) (k : Fin 45) : Bool :=
  if h : k.val < 9 then x ⟨k.val,h⟩ else
    let p := pairs[k.val-9]'(by have := table_ok.1; omega)
    x p.1 ^^ x p.2

theorem phi_lin (x y : Symbol) : phi (add x y) = add (phi x) (phi y) := by
  funext k
  have aux : ∀ a b c d : Bool, ((a ^^ c) ^^ (b ^^ d)) = ((a ^^ b) ^^ (c ^^ d)) := by decide
  simp only [phi,add]
  split
  · rfl
  · exact aux _ _ _ _

theorem phi_zero : phi nilV = nilV := by
  funext k; unfold phi; split <;> rfl

variable {α β : Type}
abbrev Outer (β : Type) := Vec (β × Fin 9)
def slice (x : Vec (β × α)) (i : β) : Vec α := fun j => x (i,j)
def encode (x : Outer β) : Vec (β × Fin 45) := fun p => phi (slice x p.1) p.2

theorem encode_inj (x y : Outer β) (e : encode x = encode y) : x = y := by
  funext p
  obtain ⟨i,j⟩ := p
  have a := congrFun e (i,⟨j.val,by omega⟩)
  simpa [encode,phi,j.isLt,slice] using a

def binary (C : Outer β → Prop) (y : Vec (β × Fin 45)) := ∃ x, C x ∧ encode x = y

theorem binary_space {C : Outer β → Prop} (s : Space C) : Space (binary C) := by
  refine ⟨⟨nilV,s.zero,?_⟩,?_⟩
  · funext p; exact congrFun phi_zero p.2
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨add x y,s.plus hx hy,funext fun p =>
      congrFun (phi_lin (slice x p.1) (slice y p.1)) p.2⟩

theorem binary_dim {C : Outer β → Prop} {k} (h : Dim C k) : Dim (binary C) k := by
  obtain ⟨l,nd,sub,b⟩ := h
  refine ⟨l.map encode,map_nd nd _ encode_inj,?_,by simpa using b⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact ⟨x,sub _ hx,rfl⟩

/-- The five field components of the symmetric products.
The local change of basis is kept separate from the outer evaluation code. -/
abbrev Twists := Fin 5 → Symbol → Symbol → Symbol
structure Change (μ : Twists) where
  read : Block → Fin 5 → Symbol
  zero : ∀ t, read nilV t = nilV
  lin : ∀ x y t, read (add x y) t = add (read x t) (read y t)
  faithful : ∀ x, (∀ t, read x t = nilV) → x = nilV
  mul : ∀ x y t, read (prodV (phi x) (phi y)) t = μ t x y

def twist (m : Symbol → Symbol → Symbol) (x y : Outer β) : Outer β :=
  fun p => m (slice x p.1) (slice y p.1) p.2

def unpack {μ : Twists} (r : Change μ) (x : Vec (β × Fin 45)) (t : Fin 5) : Outer β :=
  fun p => r.read (slice x p.1) t p.2

theorem components {μ : Twists} (r : Change μ) {C W : Outer β → Prop}
    (sp : Space W) (closed : ∀ x y, C x → C y → ∀ t, W (twist (μ t) x y))
    {x} (h : Square (binary C) x) (t : Fin 5) : W (unpack r x t) := by
  induction h with
  | zero =>
    have e : unpack r (nilV : Vec (β × Fin 45)) t = nilV := by
      funext p; exact congrFun (r.zero t) p.2
    rw [e]; exact sp.zero
  | mul a b =>
    obtain ⟨x,hx,rfl⟩ := a
    obtain ⟨y,hy,rfl⟩ := b
    have e : unpack r (prodV (encode x) (encode y)) t = twist (μ t) x y := by
      funext p; exact congrFun (r.mul (slice x p.1) (slice y p.1) t) p.2
    rw [e]; exact closed x y hx hy t
  | @plus x y _ _ a b =>
    have e : unpack r (add x y) t = add (unpack r x t) (unpack r y t) := by
      funext p; exact congrFun (r.lin (slice x p.1) (slice y p.1) t) p.2
    rw [e]; exact sp.plus a b
end Audit.C8.Inner
