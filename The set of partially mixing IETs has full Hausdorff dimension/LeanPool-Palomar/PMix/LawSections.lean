module

public import PMix.LawBalance

/-! # Proportional sections from equality at successive target floors -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open scoped InnerProductSpace Topology
variable {E B : Set ℝ} {s r b : ℕ} {K : Fin (n+2)}

open PMix.Variation
variable {R : Measure Plane} [IsFiniteMeasure R]


def RectBalance (R : Measure Plane) : Prop :=
  ∀ q I a, a < P.clock q I → ∀ s J r, r+1 < P.clock s J →
    R ((P.level q).floorSet I a ×ˢ (P.level s).floorSet J r) =
      R ((P.level q).floorSet I a ×ˢ (P.level s).floorSet J (r+1))

theorem rect_on_levels (hn : R.map Prod.snd ≪ μ) (hb : P.RectBalance R)
    (ha : a < P.clock q I) (hm : MeasurableSet B) :
    R ((P.level q).floorSet I a ×ˢ B) =
      R.map Prod.fst ((P.level q).floorSet I a) * μ B := by
  let E := (P.level q).floorSet I a
  let ν := (R.restrict (Prod.fst ⁻¹' E)).map Prod.snd
  have hr : ν ≪ μ := (Measure.absolutelyContinuous_of_le
    (Measure.map_mono Measure.restrict_le_self measurable_snd)).trans hn
  have hv (G : Set ℝ) (hg : MeasurableSet G) : ν G = R (E ×ˢ G) := by
    unfold ν
    rw [Measure.map_apply measurable_snd hg,
      Measure.restrict_apply (hg.preimage measurable_snd),Set.inter_comm]
    rfl
  have hc : P.Balanced ν := by
    intro s J r he
    rw [hv _ ((P.level s).floor_meas (Nat.lt_of_succ_lt he)),hv _ ((P.level s).floor_meas he)]
    exact hb q I a ha s J r he
  have hν : ν Set.univ = R.map Prod.fst E := by
    unfold ν
    rw [Measure.map_apply measurable_snd MeasurableSet.univ,Set.preimage_univ,
      Measure.restrict_apply_univ,Measure.map_apply measurable_fst ((P.level q).floor_meas ha)]
  have he := congrArg (fun m : Measure ℝ ↦ m B) (P.proportional hr hc)
  change ν B = (ν Set.univ • μ) B at he
  rw [hv _ hm,hν,Measure.smul_apply] at he
  exact he

end PMix.Reversal.Chain
