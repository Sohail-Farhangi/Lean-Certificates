module

public import PCoeff.AbsoluteBasis
public import PCoeff.AbsoluteGeneric

/-! # The same positive frame works throughout a generic cone -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)


theorem nonzero (h : Generic p x) (hi : i ∈ B.support) : B.proj x i ≠ 0 := by
  intro hz
  have he : Complete p (B.support.erase i) := by
    apply h
    refine ⟨B.proj x,fun j hj ↦ ?_,B.projects x⟩
    by_cases hh : j = i
    · exact hh ▸ hz
    exact B.within _ _ (fun he ↦ hj (mem_erase.mpr ⟨hh,he⟩))
  obtain ⟨z,hz',hh⟩ := he (Pi.single i 1)
  have ee := B.unique (x:=z) (y:=Pi.single i 1) (fun j hj ↦ hz' j (fun h ↦ hj (mem_of_mem_erase h)))
    (fun j hj ↦ Pi.single_eq_of_ne (fun h : j = i ↦ hj (h.symm ▸ hi)) _) hh
  have eh := hz' i (notMem_erase _ _)
  simp [ee] at eh

end Frame

end Absolute

end PMix.Fixed
