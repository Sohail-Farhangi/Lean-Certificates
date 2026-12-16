module
public import Katznelson.Radial

/-! Change from sup-sphere coordinates to Euclidean unit-vector
coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Finset

abbrev Shell (ι : Type) [Fintype ι] := Metric.sphere (0 : ι → ℂ) 1

variable {ι : Type} [Fintype ι]

def size (x : Shell ι) := ∑ i, ‖x.val i‖^2

theorem size_pos (x : Shell ι) : 0 < size x := by
  have hne : x.val ≠ 0 := ne_zero_of_mem_unit_sphere x
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ i,pow_pos (norm_pos_iff.mpr hi) _⟩

def euclid (x : Shell ι) : UnitVector ι :=
  ⟨fun i => x.val i / (Real.sqrt (size x) : ℂ),by
    simp only [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),div_pow,
      Real.sq_sqrt (size_pos x).le,← sum_div]
    exact div_self (size_pos x).ne'⟩

theorem euclid_cont : Continuous (@euclid ι _) := by
  have hc : Continuous (@size ι _) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).norm.pow 2
  exact (continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).div
    (Complex.continuous_ofReal.comp hc.sqrt)
    (fun x => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (size_pos x)).ne')).subtype_mk _

theorem spun_ne (s : ℕ) (b : ℤ) {x : ι → ℂ} (hx : x ≠ 0) :
    ch b (root s) • x ≠ 0 := by
  have he : ‖ch b (root s) • x‖ = ‖x‖ := by rw [norm_smul,ch_norm,one_mul]
  exact norm_ne_zero_iff.mp (he.symm ▸ norm_ne_zero_iff.mpr hx)

theorem euclid_radial (s : ℕ) (b : ℤ) (x : ι → ℂ) (hx : x ≠ 0) :
    euclid (radial _ (spun_ne s b hx)) =
      UnitVector.turn (b • root s) (euclid (radial x hx)) := by
  have he (i : ι) : (radial _ (spun_ne s b hx)).val i =
      ch b (root s) * (radial x hx).val i := by
    unfold radial
    simp only [norm_smul,ch_norm,one_mul,Pi.smul_apply,smul_eq_mul]
    ring
  have hs : size (radial _ (spun_ne s b hx)) = size (radial x hx) := by
    simp [size,he]
  apply Subtype.ext
  funext i
  simp only [euclid,UnitVector.turn,hs,he]
  simp only [ch,one_smul,mul_div_assoc]

end Katznelson
end
