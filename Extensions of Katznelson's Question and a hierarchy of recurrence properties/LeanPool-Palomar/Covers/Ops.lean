module
public import Covers.Lenses

/-! Addition of squared lengths and of character exponents. -/
@[expose] public section
noncomputable section
namespace Katznelson.Iris
open Set Topology Filter Function Spin
open scoped Quaternion

def merge (m : Order) (x y : ℍ) := extend m (join x y)
def cross (m : Order) (x y : ℍ) := extend m (tens x y)

theorem merge_cont (m : Order) : Continuous (uncurry (merge m)) :=
  (extend_cont m).comp join_cont

theorem cross_cont (m : Order) : Continuous (uncurry (cross m)) :=
  (extend_cont m).comp tens_cont

theorem merge_sq (m : Order) (x y : ℍ) : ‖merge m x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [merge,extend_norm,len_sq,join_size]

theorem cross_sq (m : Order) (x y : ℍ) : ‖cross m x y‖^2 = ‖x‖^2 * ‖y‖^2 := by
  rw [cross,extend_norm,len_sq,tens_size]

theorem merge_turn (m : Order) (a : ℤ) (x y : ℍ) :
    merge m (R (up m) a x) (R (up m) a y) = R m a (merge m x y) := by
  unfold merge
  rw [← extend_turn]
  congr 1
  funext i
  unfold join
  split <;> exact coords_turn _ _ _ _

theorem cross_turn (m : Order) (a b : ℤ) (x y : ℍ) :
    cross m (R (up m) a x) (R (up m) b y) = R m (a+b) (cross m x y) := by
  unfold cross
  rw [← extend_turn]
  congr 1
  funext i
  simp only [tens,coords_turn,ch_add]
  ring

end Katznelson.Iris
end
