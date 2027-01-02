import MCSPAudit.SAPatch
namespace Audit.Sampling
open Packing X7 Program Cut Repair Guards Spec.Test C8.Projection Classical
open C8 hiding add
variable {ids P : Row} {A Ω : List Bits} {truth : Signal} {R r b : Nat}

variable {inputs : List Bits} {s a c : Nat}

theorem xor_cost {x y} (p : Yes ids inputs a x) (q : Yes ids inputs c y)
    (le : a+c+1 ≤ s) : Yes ids inputs s (add x y) := by
  obtain ⟨U,t,v,hv,rfl⟩ := p
  obtain ⟨V,u,w,hw,rfl⟩ := q
  obtain ⟨W,b,e⟩ := u.move id (W := U) (ids := ids) (fun z hz => ⟨z,t.keep _ hz,fun _ _ => rfl⟩)
  obtain ⟨z,hz,m⟩ := e w hw
  have last : Build W (save W (gate Bool.xor v z)) 1 := .next _ (b.keep _ hv) hz (.nil _)
  refine ⟨_,((t.chain b).chain last).extend (by omega),gate Bool.xor v z,.inr rfl,?_⟩
  funext i
  by_cases h : i ∈ ids
  · have f : w i = z i := m i h
    simp [clamp,gate,one,h,add,f]
  · simp [clamp,gate,one,h,add]

variable {β F : Type} {k n w m h J M d g : Nat}
  {K : Arithmetic F} {X : Nat → F} {v : Fin m → Column} {E : Code (Fin m) β} {G : Grid β}

structure Restricted (Ω A tests : List Bits) (ids P : Row) (inputs : List Bits)
    (js : List Column) (s R r b w d : Nat) : Prop where
  sub : Ω ⊆ A
  cap : A.length < 2^(b+1)
  checks : Checks A tests (mcsp ids inputs s) ids P R r
  size : tests.length ≤ budget ids.length (2^(b+1)) R r
  validTests : ∀ x ∈ tests, supported ids x
  dom : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i, x i ≠ y i → i ∈ ids
  data : Data Ω ids js d
  proj : Spec.projects Ω ids w

theorem translated_plan (src : Source ids inputs v k w K X) (f : Fast m h J M G E d)
    (cost : Cost E n) (limit : a+innerCost k n G.pts.length+1 ≤ s) (big : 2 ≤ w)
    (bound : countBound inputs.length s < 2^(g+1)) (room : g*r < ids.length)
    {L : List Bits} (nd : L.Nodup) (loc : ∀ x ∈ L, supported P x)
    (cheap : ∀ x ∈ L, Yes ids inputs a x)
    (enough : countBound inputs.length s * 2^(1+3*G.pts.length) < L.length * 2^(b+1))
    (R : Nat) : ∃ Ω A tests, Restricted Ω A tests ids P inputs (C8.columns G E v) s R r b w d := by
  obtain ⟨V,draw⟩ := construct src f cost (Nat.le_refl _) big
  obtain ⟨all,dall,mem⟩ := all_positive src.addr.nd inputs s
  have cnt := count_mcsp (ids := ids) (inputs := inputs) (s := s) dall (fun x => (mem x).mp)
  have vs := draw_size draw
  rw [C8.columns,List.length_map] at vs
  obtain ⟨o,ho,hsize⟩ := thin nd loc (Nat.lt_of_le_of_lt (Nat.mul_le_mul cnt vs) enough)
  let A := slice all (linked P V o)
  have patch : Patch ids P A (mcsp ids inputs s) := by
    refine ⟨fun x hx => (mem x).mp (slice_mem.mp hx).1,?_⟩
    intro x hx y e _ ok
    obtain ⟨z,hz,l⟩ := (slice_mem.mp hx).2
    exact slice_mem.mpr ⟨(mem _).mpr ok,z,hz,fun i hi => (e i hi).symm.trans (l i hi)⟩
  have sep := no_period (symmetric src.addr s) (mcsp_zero _ _ _) (fun x => (mem x).mpr)
    (Nat.lt_of_le_of_lt cnt bound) room
  obtain ⟨ts,c,e⟩ := test_list src.addr.nd (List.ne_nil_of_length_pos (by omega)) patch sep R
  obtain ⟨tests,checks,le,ok⟩ := trim c
  obtain ⟨Ω,dΩ,coset⟩ := coset_exists ids src.addr.nd (C8.columns G E v) o
  obtain ⟨u,pr⟩ := from_powers (finGrid m) src.taps src.powers src.distinct coset dΩ
  have space : SampleSpace Ω ids (C8.columns G E v) inputs :=
    ⟨u,coset_pos coset,src.addr.nd,src.addr.full,coset_span coset,coset_closed coset,
      chars coset dΩ src.addr.nd pr big⟩
  refine ⟨Ω,A,tests,?_,hsize,checks,Nat.le_trans le (Nat.le_trans e
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_of_lt hsize)) _)),ok,
    domain coset,from_code src.ready f.apart f.pos f.le space,pr⟩
  intro x hx
  have q : add o x ∈ V := (draw.coset _).mpr (by
    rw [show add zero (add o x) = add o x by funext i; simp [zero,add]]
    exact (coset x).mp hx)
  have yes := xor_cost (cheap o ho) (of_decide_eq_true (draw.support _ q)) limit
  rw [add_back] at yes
  exact slice_mem.mpr ⟨(mem _).mpr (decide_eq_true yes),add o x,q,
    fun i _ => by simp [add]⟩

end Audit.Sampling
