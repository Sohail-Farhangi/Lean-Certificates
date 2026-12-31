module

public import PCoeff.FabricCalibrate
public import PMix.ZipScale

/-! # Independent horizontal and vertical changes of scale -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

variable {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {c h : ℝ}
  {l : List (Arrow (Fin k))} {q : Rows (Fin k)} {w : Fin k → ℝ}

def chartOn (P : ℝ → ℝ → X) (c h x y : ℝ) := P (c*x) (h*y)

theorem rescale_west {x y : ℝ} (hc : 0 < c)
    (hw : West H P (c*d) (c*x) (h*y)) :
    West (scaled H c) (chartOn P c h) d x y := by
  intro u hu
  have hv := hw (c*u) ⟨mul_pos hc hu.1,mul_le_mul_of_nonneg_left hu.2 hc.le⟩
  change H.move (c * -u) (P (c*x) (h*y)) = P (c*(x-u)) _
  rw [mul_neg,mul_sub]
  exact hv

theorem resize (hi : 0 < h) (hc : 0 < c) (F : PMix.Zip.Chart H P (c*d) p (c • x) (h • z)) :
    PMix.Zip.Chart (scaled H c) (chartOn P c h) d p x z := by
  obtain ⟨h₁,h₂,h₃,ho,ha,ht,hb⟩ := F
  simp only [roof_smul,Pi.smul_apply,smul_eq_mul,L,R,position_smul] at h₁ h₂ h₃ ho ha ht hb
  constructor
  · exact fun i ↦ pos_of_mul_pos_right (h₁ i) hi.le
  · exact fun i ↦ nonneg_of_mul_nonneg_right (h₂ i) hi
  · intro i
    exact nonpos_of_mul_nonpos_right (h₃ i) hi
  · intro i u hu t
    simpa only [chartOn,L,R,mul_add] using ho i _ (stretch hc hu) (h*t)
  · intro i u s t hu hs ht
    have hw := ha i _ (c*s) _ (stretch hc hu)
      (by rw [← mul_add]; exact stretch hc hs) (stretch hi ht)
    simpa only [chartOn,L,mul_add,scaled] using hw
  · intro i t hh
    exact rescale_west hc (ht i _ (stretch hi hh))
  intro i t hh
  exact rescale_west hc (hb i _ ⟨mul_le_mul_of_nonneg_left hh.1 hi.le,
    mul_neg_of_pos_of_neg hi hh.2⟩)


end Fabric

end PMix.Fixed
