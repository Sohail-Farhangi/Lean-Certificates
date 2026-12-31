module

public import PCoeff.CavityEnclose
public import PCoeff.CavitySmallEvent

/-! # No logarithmic factor in the compressed range -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Cavity
variable {f g : Fin k → ℕ} {N₀ : ℕ}

open Dock Return PMix.Marker Radial


theorem small_bound (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (i : Fin k) (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Ioc (0:ℝ) 1,
      volume (Dock.region p (compacted p i (a*u)) (readWidth i)) ≤
        ENNReal.ofReal (K*u^(k-1)) := by
  refine ⟨2*a^(k-1)*(volume (vault p i)).toReal,by positivity,?_⟩
  intro u hu
  refine (measure_mono (small_cover p i (mul_pos ha hu.1))).trans_eq ?_
  rw [compress_volume i (mul_pos ha hu.1),mul_pow,
    show 2*a^(k-1)*(volume (vault p i)).toReal*u^(k-1) =
      2*(a^(k-1)*u^(k-1))*(volume (vault p i)).toReal by ring,
    ENNReal.ofReal_mul (show 0 ≤ 2*(a^(k-1)*u^(k-1)) by have := hu.1; positivity),
    ENNReal.ofReal_toReal (vault_finite hp ho i).ne]

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
