module

public import PMix.LawLevels

/-! # A balanced absolutely continuous law is invariant -/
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

variable {ν τ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure τ]


def Balanced (ν : Measure ℝ) : Prop :=
  ∀ q J a, a+1 < P.clock q J →
    ν ((P.level q).floorSet J a) = ν ((P.level q).floorSet J (a+1))

theorem invariant_law (hn : ν ≪ μ) (hb : P.Balanced ν) :
    MeasurePreserving (exchange (evenOrder n) x) ν ν := by
  have ht := exchange_preserves (evenOrder n) P.norm
  have hm := hn.map ht.measurable
  rw [ht.map_eq] at hm
  refine ⟨ht.measurable,P.ext_levels hm hn ?_⟩
  rintro q J (_|r) hr he
  · exact False.elim (lt_irrefl _ hr)
  rw [Measure.map_apply ht.measurable ((P.level q).floor_meas he),← hb q J r he]
  apply measure_congr
  have ha : ∀ᵐ t ∂ν, t ∈ Set.Ico (0:ℝ) 1 := hn.ae_le (ae_restrict_mem measurableSet_Ico)
  filter_upwards [ha] with t ht'
  have hc := (P.level q).climb_floor_iff (m := 1) (a := r) (i := J) P.norm ht'
  rw [Nat.add_comm 1 r] at hc
  exact propext hc

theorem proportional (hn : ν ≪ μ) (hb : P.Balanced ν) :
    ν = ν Set.univ • μ := by
  obtain ⟨c,hc⟩ := P.ergodic.eq_smul_of_absolutelyContinuous (P.invariant_law hn hb) hn
  rw [hc]
  simp

end PMix.Reversal.Chain
