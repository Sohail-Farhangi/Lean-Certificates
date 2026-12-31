module

public import PCoeff.FlintLock
public import PCoeff.StrandVector
public import PCoeff.StrandPole

/-! # Transporting integral multiplicity by a pole equality -/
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

namespace Flint
open Prism.Hinge.Strand Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}


theorem change {N : List (Arrow (Fin k))} (h : Walk p M q) (hp : p.Valid)
    (h' : Walk p N r) (he : pole M i = pole N i) (hm : multiple q (undo M f) i) :
    multiple r (undo N f) i := by
  obtain ⟨n,hn,hv⟩ := hm
  have hs : height q (undo M f - (n:ℝ) • Pi.single i 1) = 0 := by
    change row q (_ - _) = 0
    rw [map_sub,map_smul,sub_eq_zero]; exact hv
  have hk := ker_walk h hp hs
  rw [mulVec_sub,mulVec_smul,cancel h] at hk
  change height p (f - (n:ℝ) • pole M i) = 0 at hk
  rw [he,pole,← mulVec_smul,← cancel h' f,← mulVec_sub] at hk
  refine ⟨n,hn,?_⟩
  have hy := height_walk h' hp (undo N f - (n:ℝ) • Pi.single i 1)
  rw [hk,zero_vecMul] at hy
  change row r (_ - _) = 0 at hy
  rw [map_sub,map_smul,sub_eq_zero] at hy
  exact hy

end Flint
end Harbor
end RankBand
end PMix.Fixed
