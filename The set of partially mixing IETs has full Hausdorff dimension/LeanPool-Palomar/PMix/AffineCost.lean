module

public import PMix.AffineLine

/-! # An affine-line weight contracts on a free block -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge PMix.Tree
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {h z : Row k} {δ θ : ℝ} {M : Square k}

theorem altitude_mul (hh : Direction δ h) (hz : 0 < altitude h z) (hm : Admissible δ M) :
    altitude (h ᵥ* M) (z ᵥ* M) = altitude h z *
      flux M (first (lineFlag hh hz)) (transverseRow (lineFlag hh hz)) := by
  change _ = altitude h z * flux M ((total h)⁻¹ • h) ((altitude h z)⁻¹ • center h z)
  have ht := hh.pos
  have hM := (hh.image hm).pos
  rw [flux,center,smul_vecMul,smul_vecMul,sub_vecMul,smul_vecMul,cross_scale,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),total_smul]
  unfold altitude at hz ⊢
  have ho : 0 < ‖cross h z‖ := (div_pos_iff_of_pos_right ht).mp hz
  field_simp

theorem cost_mul (hh : Direction δ h) (hz : 0 < altitude h z) (hm : Admissible δ M) (θ : ℝ) :
    cost θ (h ᵥ* M) (z ᵥ* M) = cost θ h z *
      Real.exp (-θ * increment M (lineFlag hh hz)) := by
  have hp : 0 < flux M (first (lineFlag hh hz)) (transverseRow (lineFlag hh hz)) :=
    (lineFlag hh hz).2.1.flux_pos hm
  rw [cost,altitude_mul hh hz hm,Real.mul_rpow hz.le hp.le,Real.rpow_def_of_pos hp,
    mul_comm (Real.log _)]
  rfl

variable {ι : Type*} [Fintype ι] {A : ι → Square k}

def FreeStep (P : Dictionary ι) (A : ι → Square k) (δ : ℝ) (m : ℕ) (θ q : ℝ) : Prop :=
  ∀ (h z : Row k), Direction δ h → 0 < altitude h z → ∀ j,
    P.iid.ev j m (fun w ↦ cost θ (h ᵥ* multiply A w) (z ᵥ* multiply A w)) ≤
      cost θ h z * Real.exp (-q)

theorem free_step (ha : Rich A δ) (P : Dictionary ι) :
    ∃ (m : ℕ) (θ q : ℝ), 0 < m ∧ 0 < θ ∧ 0 < q ∧ FreeStep P A δ m θ q := by
  obtain ⟨m,t,q,hm,ht,hq,hg⟩ := ha.negative P
  refine ⟨m,t,q,hm,ht,hq,?_⟩
  intro h z hh hz j
  have he (w) := cost_mul hh hz (Admissible.words ha.adm w) t
  simp only [he,Trials.scale]
  exact mul_le_mul_of_nonneg_left (hg j _) (hh.cost_nonneg _ _)

end PMix.Window
