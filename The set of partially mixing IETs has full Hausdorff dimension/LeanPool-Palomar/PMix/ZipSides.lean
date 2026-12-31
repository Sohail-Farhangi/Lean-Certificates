module

public import PMix.ZipTable

/-! # The update of the polygon heights -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors Set
open scoped Matrix

variable {α X : Type*} [DecidableEq α] {H : Motion X} {P : ℝ → ℝ → X} {d : ℝ}
    {p q : Rows α} {x y a b : α → ℝ} {e : Arrow α}

variable {w l : α}

structure TopStep (p q : Rows α) (x y a b : α → ℝ) (w l : α) (d : ℝ) : Prop where
  real : Table w l (L p x) (R p x) (L q y) (R q y) x y
  aux : Table w l (L p a) (R p a) (L q b) (R q b) a b
  ne : w ≠ l
  old : 0 < x l
  pos : 0 < y w
  bound : d ≤ y w

namespace TopStep
variable (T : TopStep p q x y a b w l d)
include T

theorem shifted : R q b l = R p a l - roof p a w := by
  rw [T.aux.moved,roof]
  linarith only [T.aux.adj]

theorem higher : roof q b l = roof p a l + roof p a w := by
  rw [roof,T.aux.win,T.shifted]
  unfold roof
  ring

theorem same {i : α} (hi : i ≠ l) : roof q b i = roof p a i := by
  rw [roof,T.aux.win,T.aux.lose i hi,roof]

end TopStep

structure BottomStep (p q : Rows α) (x y a b : α → ℝ) (w l : α) (d : ℝ) : Prop where
  real : Table w l (R p x) (L p x) (R q y) (L q y) x y
  aux : Table w l (R p a) (L p a) (R q b) (L q b) a b
  ne : w ≠ l
  old : 0 < x l
  pos : 0 < y w
  bound : d ≤ y w

namespace BottomStep
variable (T : BottomStep p q x y a b w l d)
include T

theorem shifted : L q b l = L p a l + roof p a w := by
  rw [T.aux.moved,roof]
  linarith only [T.aux.adj]

theorem higher : roof q b l = roof p a l + roof p a w := by
  rw [roof,T.aux.win,T.shifted]
  unfold roof
  ring

theorem same {i : α} (hi : i ≠ l) : roof q b i = roof p a i := by
  rw [roof,T.aux.win,T.aux.lose i hi,roof]

end BottomStep

end PMix.Zip
