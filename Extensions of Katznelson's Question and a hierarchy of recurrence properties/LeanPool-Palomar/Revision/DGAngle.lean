module
public import Katznelson.Pixels
public import Katznelson.Phase

/-! Inverse phase estimate on the annulus, without choosing a continuous logarithm. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin


def ang (p : ℕ) (u : ℂ) := (p:ℝ) * (u.arg/(2*Real.pi))

theorem radial {p : ℕ} (hp : 0 < p) (u : ℂ) :
    (‖u‖:ℂ) * ch 1 ((ang p u / p : ℝ) : Torus) = u := by
  rw [ang,mul_div_cancel_left₀ _ (by positivity : (p:ℝ) ≠ 0),ch,one_smul,
    AddCircle.toCircle_apply_mk,div_one,mul_div_cancel₀ _ (by positivity),Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I _

theorem chord {ε : ℝ} (h : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x y : Torus, ‖ch 1 x - ch 1 y‖ < δ → dist x y < ε := by
  have hi : Injective (ch 1) := by
    intro a b he
    apply AddCircle.injective_toCircle one_ne_zero
    exact Subtype.ext (by simpa only [ch,one_smul] using he)
  have emb := ((ch_cont 1).isClosedEmbedding hi).isEmbedding
  let e := emb.toHomeomorph
  let _ : CompactSpace (Set.range (ch 1)) := isCompact_iff_compactSpace.mp (isCompact_range (ch_cont 1))
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) ε h
  refine ⟨δ,hδ,fun x y he => ?_⟩
  have h₁ : dist (e x) (e y) < δ := by
    rw [Subtype.dist_eq,dist_eq_norm]
    simpa only [e,Topology.IsEmbedding.toHomeomorph_apply_coe] using he
  simpa using hd h₁

theorem phase_test {ρ : ℝ} (S : Scale ρ) :
    ∃ δ > (0:ℝ), ∀ u v : ℂ, ∀ e : ℤ, 1/4 < ‖v‖ →
      ‖v - ch e (root S.P) * u‖ < δ → Tracks S.P S.ν (ang S.P u) (ang S.P v) e := by
  have hp : 0 < (S.P:ℝ) := by exact_mod_cast S.hp
  obtain ⟨δ,hδ,hd⟩ := chord (div_pos S.hn hp)
  refine ⟨δ/8,by positivity,fun u v e hv he => ?_⟩
  let x := ang S.P u
  let y := ang S.P v
  let a : Torus := ((y / S.P : ℝ) : Torus)
  let b : Torus := (((e:ℝ)/S.P + x/S.P : ℝ) : Torus)
  have hr : (‖u‖:ℂ) * ch 1 b = ch e (root S.P) * u := by
    have ht : b = e • root S.P + ((x/S.P:ℝ):Torus) := by
      rw [root,← AddCircle.coe_zsmul,zsmul_eq_mul,mul_one_div,← AddCircle.coe_add]
    rw [ht,ch_add',mul_left_comm,radial S.hp]
    simp [ch]
  have h₁ : |‖v‖ - ‖u‖| < δ/8 := by
    simpa only [norm_mul,ch_norm,one_mul] using (abs_norm_sub_norm_le _ _).trans_lt he
  have h₂ : ‖v‖ * ‖ch 1 a - ch 1 b‖ < δ/4 := by
    rw [show ‖v‖ = ‖(‖v‖:ℂ)‖ by simp,← norm_mul,mul_sub,radial S.hp]
    apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (ch e (root S.P)*u) _)
    rw [← hr,← sub_mul,norm_mul,ch_norm,mul_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_sub_comm,hr]
    linarith
  have hc := hd a b (by nlinarith)
  rw [dist_eq_norm,show a-b = (((y/S.P-((e:ℝ)/S.P+x/S.P)):ℝ):Torus) from
    (AddCircle.coe_sub _ _ _).symm,UnitAddCircle.norm_eq] at hc
  refine ⟨round (y/S.P-((e:ℝ)/S.P+x/S.P)),?_⟩
  rw [lt_div_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_of_pos hp] at hc
  refine le_of_eq_of_le ?_ hc.le
  congr 1
  change y-x-_ = _
  field_simp
  ring

end Katznelson.DualGraph
end
