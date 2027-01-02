import MCSPAudit.ZExample
namespace Audit.Anchor
open Program Cut Packing Repair O11 IR X7 Comp Classical
noncomputable section

def Vanish (rows : Forms) (f : Signal) := ∀ d, Silent rows d → f d = false
def SameOn (rows : Forms) (a b : Signal) := ∀ d, Silent rows d → a d = b d
def OpenPair (rows : Forms) (a b : Signal) :=
  ¬ Vanish rows a ∧ ¬ Vanish rows b ∧ ¬ SameOn rows a b

def mux (t : Bool) (a : Signal) := if t then a else blank

def result (rows : Forms) (k l r : Bool) (a b : Signal) : Signal :=
  if Vanish rows a then mux (!k || l) b
  else if Vanish rows b then mux (!k || r) a
  else if SameOn rows a b then mux (k && (l == r)) a
  else if k then mux l b else X7.plus a b

def test (rows : Forms) (k : Bool) (a b : Signal) : Forms :=
  if k ∧ OpenPair rows a b then [a] else []

def delta (k l r u v : Bool) :=
  logic k (l ^^ u) (r ^^ v) ^^ logic k l r

theorem local_rule {rows a b d} (k l r : Bool) (h : Silent rows d)
    (m : Silent (test rows k a b) d) :
    result rows k l r a b d = delta k l r (a d) (b d) := by
  unfold result
  split
  next ha =>
    rw [ha d h]
    cases k <;> cases l <;> cases r <;> cases e : b d <;> simp [mux,blank,delta,logic,e]
  next ha =>
    split
    next hb =>
      rw [hb d h]
      cases k <;> cases l <;> cases r <;> cases e : a d <;> simp [mux,blank,delta,logic,e]
    next hb =>
      split
      next he =>
        rw [← he d h]
        cases k <;> cases l <;> cases r <;> cases e : a d <;> simp [mux,blank,delta,logic,e]
      next he =>
        cases k
        · cases l <;> cases r <;> simp [delta,logic,X7.plus] <;>
            cases a d <;> cases b d <;> decide
        · have u : a d = false := m a (by simp [test,OpenPair,ha,hb,he])
          rw [u]
          cases l <;> cases r <;> cases e : b d <;> simp [mux,delta,logic,blank,e]

theorem aliases {rows k l r a b} (easy : ¬ (k = false ∧ OpenPair rows a b)) :
    result rows k l r a b = blank ∨ result rows k l r a b = a ∨
    result rows k l r a b = b := by
  unfold result mux
  split
  · split <;> simp
  next ha =>
    split
    · split <;> simp
    next hb =>
      split
      · split <;> simp
      next he =>
        have := show k = true from by
          cases z : k
          · exact False.elim (easy ⟨z,ha,hb,he⟩)
          · rfl
        rw [this,if_pos rfl]
        split <;> simp

theorem genuine {rows a b} (openPair : OpenPair rows a b) :
    ∃ d, Silent rows d ∧ a d = true := by
  apply byContradiction
  intro bad
  exact openPair.1 (fun d h => Bool.eq_false_iff.mpr (fun t => bad ⟨d,h,t⟩))

end
end Audit.Anchor
