module

public import PCoeff.CutTube

/-! # Generic rational independence of the entry widths -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}


open PMix.Window Sector

def line (v : Space k) : Space k →ₗ[ℝ] ℝ where
  toFun x := x ⬝ᵥ v
  map_add' _ _ := by rw [add_dotProduct]
  map_smul' _ _ := by simp [smul_dotProduct]

theorem ae_line (v : Space k) : ∀ᵐ x : Space k, v ≠ 0 → x ⬝ᵥ v ≠ 0 := by
  by_cases h : v = 0
  · exact Eventually.of_forall (fun _ hh ↦ (hh h).elim)
  have hn : LinearMap.ker (line v) ≠ ⊤ := by
    intro he
    apply h
    funext i
    have hh : (Pi.single i 1 : Space k) ∈ LinearMap.ker (line v) :=
      by rw [he]; exact Submodule.mem_top
    change (Pi.single i 1 : Space k) ⬝ᵥ v = 0 at hh
    rwa [single_dotProduct,one_mul] at hh
  apply ae_iff.mpr
  exact measure_mono_null (t := (LinearMap.ker (line v) : Set (Space k)))
    (fun _ hx ↦ not_not.mp (not_imp.mp hx).2) (Measure.addHaar_submodule volume _ hn)

theorem ae_dir (L : Space k →ₗ[ℝ] ℝ) {S : Set (Space k)} (hs : MeasurableSet S)
    (v : Space k) (hv : v ≠ 0) : ∀ᵐ x ∂rays L S, x ⬝ᵥ v ≠ 0 := by
  have hm : MeasurableSet {x : Space k | x ⬝ᵥ v ≠ 0} :=
    (measurableSet_eq_fun (line v).continuous_of_finiteDimensional.measurable
      (measurable_const (a:=(0:ℝ)))).compl
  rw [rays,ae_map_iff (dir_meas L).aemeasurable hm]
  filter_upwards [ae_restrict_mem (cut_meas L hs 1),ae_restrict_of_ae (ae_line v)] with x hx hi
  rw [dir,smul_dotProduct,smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero hx.2.1.ne') (hi hv)

theorem law_independent (C : Cut p E J) :
    ∀ᵐ a ∂pairedLaw p E J, Independent a.1 := by
  have hh : ∀ᵐ x ∂rays (breadth k) (slice J), Independent x := by
    have he (u : Fin k → ℤ) : ∀ᵐ x ∂rays (breadth k) (slice J),
        integerRow u ≠ 0 → x ⬝ᵥ integerRow u ≠ 0 := by
      by_cases h : integerRow u = 0
      · exact Eventually.of_forall fun _ ht ↦ (ht h).elim
      exact (ae_dir _ (breadth_patch C).meas _ h).mono fun _ hx _ ↦ hx
    filter_upwards [ae_all_iff.mpr he] with x hx v hv hn
    obtain ⟨u,rfl⟩ := hv
    exact hx u hn
  exact law_abs.ae_le (Measure.quasiMeasurePreserving_fst.ae hh)

end RankBand

end PMix.Fixed
