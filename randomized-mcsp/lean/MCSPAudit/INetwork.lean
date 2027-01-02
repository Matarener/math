import MCSPAudit.ITie
namespace Audit.IR
open Program Cut Packing Repair O11
open X7 (supported)
open Classical

structure Net (U : Domain) (t : Tap) (o : Wire) (p : Prog) (s : Env)
    (h : List Signal) (x y : Bits) (a : Nat) (f : Nat → Nat) (v w : Row) (rs : Rules) : Prop where
  nd : w.Nodup
  len : w.length = v.length + binOut p (s x) (s y)
  count : rs.length ≤ S p + width t p
  cost : (Packing.pins rs).length + O11.losses p (s x) (s y) ≤
    binPins p (s x) (s y) + binOut p (s x) (s y) + 2*width t p
  project : ∀ c d m, U m → solves c rs d → s m = mix c d f (s x) (s y) →
    (∀ g ∈ h, g m = g (side a c d x y)) → eval o p (s m) = eval o p (s x)
  rooted : ∀ c d, solves c rs d → vanishes d v → vanishes d w

theorem cut_rules {c d u v} (h : solves c (u++v) d) :
    solves c u d ∧ solves c v d :=
  ⟨fun r hr => h r (List.mem_append_left _ hr),fun r hr => h r (List.mem_append_right _ hr)⟩

theorem network {U t o p s h x y a f v} (tr : Tracks U t p s h)
    (hx : U x) (hy : U y) (ha : a ∈ v)
    (nd : v.Nodup) (dom : domain (s x) (s y) f v) (equal : eval o p (s y) = eval o p (s x)) :
    ∃ w rs, Net U t o p s h x y a f v w rs := by
  induction p generalizing s h f v with
  | nil =>
    refine ⟨v,[],nd,rfl,Nat.le_refl _,Nat.le_refl _,?_,fun _ _ _ e => e⟩
    intro c d m _ _ eq _
    simp [eval,Wire.read] at equal
    simp [eval,Wire.read,eq,mix,pick,equal]
  | cons g p ih =>
    cases g with
    | bin g =>
      let i := Inst.bin g
      obtain ⟨z,hz⟩ := fresh v
      have hn : (O11.grow v i (s x) (s y) z).Nodup := by unfold O11.grow; split <;> simp [nd,hz]
      have mem : a ∈ O11.grow v i (s x) (s y) z := by unfold O11.grow; split <;> simp [ha]
      obtain ⟨w,rs,b⟩ := ih (s := advance s i) (h := h) tr mem hn
        (dom_next i _ _ f v z dom) equal
      refine ⟨w,rules i (s x) (s y) f z ++ rs,b.nd,?_,?_,?_,?_,?_⟩
      · have l := b.len
        have r : (O11.grow v i (s x) (s y) z).length =
            v.length + diff (val i (s x)) (val i (s y)) := by
          unfold O11.grow diff
          cases val i (s x) <;> cases val i (s y) <;> simp
        rw [r] at l
        simp only [advance,binOut,i,val,show tick (.bin g) = step g from rfl] at l ⊢
        omega
      · have m := b.count
        have k := (rule_budget i (s x) (s y) f z).1
        simp only [S,i,ordinary,Inst.args,List.length_cons,List.length_nil,List.length_append,width] at m k ⊢
        omega
      · have m := b.cost
        have k := (rule_budget i (s x) (s y) f z).2
        simp only [Packing.pins,List.flatMap_append,List.length_append,O11.losses,
          binPins,binOut,advance,i,width,val,toll,show tick (.bin g) = step g from rfl] at m k ⊢
        omega
      · intro c d m hm ok eq past
        apply b.project c d m hm (cut_rules ok).2 _ past
        unfold advance
        rw [eq,mix_step _ _ _ _ _ _ _ (cut_rules ok).1]
      · intro c d ok e
        exact b.rooted c d (cut_rules ok).2 (root_next _ _ _ _ _ _ dom c d (cut_rules ok).1 e)
    | ask q =>
      obtain ⟨w,rs,b⟩ := ih tr.2 ha nd (dom_ask q f a ha dom) equal
      have k := ties_cost a f (t p) (s x) (s y)
      refine ⟨w,ties a f (t p) (s x) (s y) ++ rs,b.nd,b.len,?_,?_,?_,?_⟩
      · have m := b.count
        simp only [S,ordinary,width,List.length_append] at m ⊢
        omega
      · have m := b.cost
        simp only [Packing.pins,List.flatMap_append,List.length_append,O11.losses,inc,
          binPins,binOut,advance,width] at m k ⊢
        omega
      · intro c d m hm ok eq past
        obtain ⟨now,step⟩ := tie_reply tr a f c d x y m hx hy hm eq past (cut_rules ok).1
        apply b.project c d m hm (cut_rules ok).2 step
        intro g hg
        rcases List.mem_cons.mp hg with rfl|hg
        · exact now
        · exact past g hg
      · exact fun c d ok e => b.rooted c d (cut_rules ok).2 e

end Audit.IR
