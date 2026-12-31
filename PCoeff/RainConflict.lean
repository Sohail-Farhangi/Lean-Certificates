module

public import PCoeff.RainCompare

/-! # A reversed count comparison confines all starts to one strip -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Rain
variable {F G : Set ℝ}


open Prism.Hinge.Strand

theorem conflict (hp : p.Valid) (hx : ∀ i, 0 < x i) (hu : Run p x f n d a)
    (ht : Terminal p.top i) (hb : Terminal p.bottom j) (hd : 0 ≤ d)
    (hw : x i ≤ x j) (hf : f j < f i) :
    a ∈ Ico (position p.bottom x j) (position p.bottom x j+d) := by
  have hh := (comparison hp hx hu ht hb hd).2 hw
  rw [band,probe,probe] at hh
  split_ifs at hh <;> constructor <;> linarith

theorem separated (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hu : Run p x f n d a) (hv : Run p x f m d b) (hl : a+d ≤ b)
    (ht : Terminal p.top i) (hb : Terminal p.bottom j) (hd : 0 ≤ d)
    (hw : x i ≤ x j) : f i ≤ f j := by
  by_contra! hf
  exact ((conflict hp hx hv ht hb hd hw hf).2.not_ge
    ((add_le_add_left (conflict hp hx hu ht hb hd hw hf).1 _).trans hl))

end Rain
end Harbor
end RankBand
end PMix.Fixed
