module
public import Katznelson.ListChop

/-! Suffix of the nonlinear backward walk. The rank of a gate is its offset plus the initial row number. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

variable {k n : ℕ} {g g' : ℕ → Gate} {h h' : ℕ → Spin}

def tailWalk (k : ℕ) : ℕ → (ℕ → Gate) → (ℕ → Spin) → Spin → Spin
  | 0,_,_,v => v
  | n+1,g,h,v => if k < n then tailWalk k n g h (transform n (g n) v * h n) else v

theorem walk_eq (hg : ∀ i < n, g i = g' i) (hh : ∀ i < n, h i = h' i) (v : Spin) :
    walk n g h v = walk n g' h' v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [walk,walk,hg n (by omega),hh n (by omega)]
    exact ih (fun i hi => hg i (by omega)) (fun i hi => hh i (by omega)) _

theorem tail_eq (hg : ∀ i, k < i → i < n → g i = g' i)
    (hh : ∀ i, k < i → i < n → h i = h' i) (v : Spin) :
    tailWalk k n g h v = tailWalk k n g' h' v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [tailWalk,tailWalk]
    split
    · rw [hg n (by assumption) (by omega),hh n (by assumption) (by omega)]
      exact ih (fun i hi hj => hg i hi (by omega)) (fun i hi hj => hh i hi (by omega)) _
    rfl

theorem break_walk (hk : k < n) (g : ℕ → Gate) (h : ℕ → Spin) (v : Spin) :
    walk n g h v = walk k g h (transform k (g k) (tailWalk k n g h v) * h k) := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    rw [walk,tailWalk]
    split
    · exact ih (by omega) _
    have he : k = n := by omega
    subst k
    rfl

end Katznelson.Refresh
end
