import MCSPAudit.RRLayers
namespace Audit.C8.RR
open Inner F512 Classical
variable {β R : Type}

/-- Entry i represents the coefficient of t^(-(i+1)). -/
abbrev Part := Nat → Symbol
def bounded (n : Nat) (x : Part) := ∀ i, n ≤ i → x i = nilV

variable (A : Pointed β R)

def equivalent (x y : Part) :=
  ∃ f, ∀ i, A.cf f (i+1) = add (x i) (y i)

def normal (n : Nat) (x : Part) :=
  bounded n x ∧ ∀ i, occurs A (i+1) → x i = nilV

theorem add_eq {a b : Symbol} (h : add a b = nilV) : a = b := by
  funext i
  have e : (a i ^^ b i) = false := congrFun h i
  cases p : a i <;> cases q : b i <;> simp_all

theorem unique {n m x y} (hx : normal A n x) (hy : normal A m y)
    (e : equivalent A x y) : x = y := by
  obtain ⟨f,h⟩ := e
  have z : A.pole f = 0 := by
    cases p : A.pole f with
    | zero => rfl
    | succ i =>
      have oc : occurs A (i+1) := ⟨f,p⟩
      have k := A.leading f (by rw [p,h,hx.2 i oc,hy.2 i oc,field.zero])
      rw [k,A.c0] at p; omega
  funext i
  apply add_eq
  rw [← h]; exact A.above _ _ (by omega)

def put (n : Nat) (x : Part) (c : Symbol) : Part := fun i => if i = n then c else x i

theorem normals (n : Nat) :
    ∃ l : List Part, l.Nodup ∧ (∀ x ∈ l, normal A n x) ∧ l.length = 512^gaps A n := by
  induction n with
  | zero => exact ⟨[fun _ => nilV],by simp,by simp [normal,bounded],by simp [gaps]⟩
  | succ n ih =>
    obtain ⟨l,nd,sub,len⟩ := ih
    by_cases h : occurs A (n+1)
    · refine ⟨l,nd,?_,by rw [gaps,if_pos h,Nat.add_zero,len]⟩
      exact fun x hx => ⟨fun i hi => (sub x hx).1 i (by omega),(sub x hx).2⟩
    obtain ⟨B,b⟩ := cardinal
    let pairs := l.flatMap (fun x => B.pts.map (fun c => (x,c)))
    have fst {x c} (m : (x,c) ∈ pairs) : x ∈ l := by
      obtain ⟨y,hy,w⟩ := List.mem_flatMap.mp m
      obtain ⟨d,_,e⟩ := List.mem_map.mp w
      have a : y = x := congrArg Prod.fst e
      exact a ▸ hy
    refine ⟨pairs.map (fun p => put n p.1 p.2),map_on (cross_nd nd B.nd) _ ?_,?_,?_⟩
    · rintro ⟨x,c⟩ hx ⟨y,d⟩ hy e
      change put n x c = put n y d at e
      have cd : c = d := by simpa [put] using congrFun e n
      have xy : x = y := by
        funext i
        by_cases k : i = n
        · rw [k,(sub x (fst hx)).1 n (Nat.le_refl _),(sub y (fst hy)).1 n (Nat.le_refl _)]
        · simpa [put,k] using congrFun e i
      rw [xy,cd]
    · intro y hy
      obtain ⟨⟨x,c⟩,hx,rfl⟩ := List.mem_map.mp hy
      have u := sub x (fst hx)
      constructor
      · intro i hi; simp [put,show i ≠ n by omega,u.1 i (by omega)]
      · intro i hi
        have q : i ≠ n := by intro e; exact h (e ▸ hi)
        simp [put,q,u.2 i hi]
    · rw [List.length_map,gaps,if_neg h,Nat.pow_succ,← len]
      exact X7.flat_size _ _ _ (by simp [b])

end Audit.C8.RR
