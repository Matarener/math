import MCSPAudit.ZFold
namespace Audit.Comp
open Program Cut Packing Repair O11 IR
open Classical

theorem prefix_eq (l : Row) (x y : Bits) (u v : List Bool) :
    l.map x ++ u = l.map y ++ v ↔ (∀ i ∈ l, x i = y i) ∧ u = v := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih,and_assoc]

theorem fiber_aux {U t p s h} (tr : Tracks U t p s h)
    (o : Wire) (k x y : Bits) (hx : U x) (hy : U y)
    (past : ∀ f ∈ h, f x = f y) (a : agree k (s x) (s y)) :
    (runF o (frozen t p k (s x)) (s y) = actual t o p (s x) ↔
      actual t o p (s y) = actual t o p (s x)) := by
  induction p generalizing s h k with
  | nil => rfl
  | cons g p ih =>
    cases g with
    | bin g =>
      rw [frozen,(bin_agree o _ _ a).1]
      exact ih (s := advance s (.bin g)) (h := h) tr _ past (bin_agree o g [] a).2
    | ask q =>
      rw [frozen,runF,actual,actual,prefix_eq,prefix_eq]
      apply and_congr_right
      intro pins
      have e : signal s (.ask q) x = signal s (.ask q) y := by
        apply byContradiction
        intro ne
        have amb : Amb U h (signal s (.ask q)) := ⟨x,y,hx,hy,past,ne⟩
        rw [tr.1,takePins,if_pos amb] at pins
        exact ne (same_val _ _ _ (fun i hi => (pins i hi).symm))
      have u : val (.ask q) (s x) = val (.ask q) (s y) := e
      rw [u]
      apply ih tr.2
      · intro f hf
        rcases List.mem_cons.mp hf with rfl|hf
        · exact e
        · exact past f hf
      · intro j hj
        by_cases ne : j = q.dst
        · simp [advance,tick,write,Inst.dst,ne,u]
        · simp [updateK,write,ne] at hj
          simp [advance,tick,write,Inst.dst,ne,a j hj]

theorem actual_ok (t : Tap) (o : Wire) (p : Prog) (x y : Bits) :
    (actual t o p x).length = IR.width t p + 1 ∧
    (actual t o p y = actual t o p x → eval o p y = eval o p x) := by
  induction p generalizing x y with
  | nil => simp [actual,IR.width,eval]
  | cons g p ih =>
    cases g with
    | bin g => exact ih _ _
    | ask q =>
      have u := ih (tick (.ask q) x) (tick (.ask q) y)
      rw [actual,actual,prefix_eq]
      exact ⟨by simp [u.1,IR.width,Nat.add_assoc],fun h => u.2 h.2⟩

theorem specialize {U t p} (tr : Tracks U t p id []) (o : Wire) (w : Guesses)
    (x : Bits) (hx : U x) :
    let f := frozen t p zero x
    costF f + saveX p zero + saveA p zero = S p ∧
    fixedLeaves t o w p 0 0 id + 2*costF f ≤ 2*S p + IR.width t p + 1 ∧
    (runF o f x).length = IR.width t p + 1 ∧
    ∀ y, U y → (runF o f y = runF o f x ↔ actual t o p y = actual t o p x) ∧
      (runF o f y = runF o f x → eval o p y = eval o p x) := by
  dsimp only
  rw [billed,Comp.anchor]
  have z := size t p zero x
  have a := balance t o p zero
  refine ⟨z,by omega,(actual_ok t o p x x).1,?_⟩
  intro y hy
  have h := fiber_aux tr o zero x y hx hy (by simp) (by simp [agree,zero])
  exact ⟨h,fun e => (actual_ok t o p x y).2 (h.mp e)⟩

end Audit.Comp
