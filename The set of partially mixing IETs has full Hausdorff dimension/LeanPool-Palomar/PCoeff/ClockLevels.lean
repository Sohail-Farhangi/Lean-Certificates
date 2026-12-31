module

public import PCoeff.ClockIndex

/-! # Transferring a simultaneous model back to the length simplex -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}

open SectionMap
namespace Origin
variable (O : Origin r) {g : Bool} {s : Set (Fin k → ℝ)}


def CleanOrder (g : Bool) := g = true →
  ∀ i j : Fin k, i.val+1 = j.val → (O.π i).val+1 ≠ (O.π j).val

theorem always : O.CleanOrder false := by intro h; contradiction

def levels (a : ℝ) :=
  {x : Fin k → ℝ | Normalized x ∧ both a (O.old x)}

theorem dim_levels [NeZero k] (hg : O.CleanOrder g) (a : ℝ) :
    dimH (O.levels a) ≤ dimH (lengths O.π g (both a)) := by
  have hs : O.levels a ⊆ simplex k := fun _ h ↦ ⟨fun i ↦ (h.1.1 i).le,h.1.2⟩
  rw [← O.dim_index hs]
  apply dimH_mono
  rintro _ ⟨x,⟨hx,hh⟩,rfl⟩
  have hn := O.norm_index hx
  exact ⟨hn,fun h ↦ (genuine_iff _ hn).mpr (hg h),O.old_eq x ▸ hh⟩

end Origin

end Clock

end PMix.Fixed
