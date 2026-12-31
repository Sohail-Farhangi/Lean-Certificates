module

public import PCoeff.PlantFlat

/-! # Prefix comparison for all rare tests together -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure PMix.Tree
open scoped Classical
namespace Plant
variable {α ι : Type} [Fintype ι] {G : Gauge α} {p ε : ℝ} {n : ℕ}

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable {E : List ι → ℕ → List ι → Prop} {P : Dictionary ι}


def Paid (P : Dictionary ι) (ε : ℝ) (ν : Measure (ℕ → ι)) :=
  ∀ n : ℕ, ∀ v : Fin n → ι, ν.real {ω | flat ω n = v} ≤ exp (ε*n) * ∏ i, P.free (v i)

theorem survive (h : PMix.Window.RareTest P E) (he : 0 < ε) :
    ∃ ν : Measure (ℕ → ι), IsProbabilityMeasure ν ∧
      (∀ᵐ ω ∂ν, PMix.Window.Avoids E ω) ∧ Paid P ε ν := by
  obtain ⟨T,hT⟩ := h.survivor
  obtain ⟨ξ,hξ,_,hx⟩ := PMix.choose_inflation T.hρ T.decay
  let δ := min ε ξ
  have hd : 0 < δ := lt_min he hξ
  have ht : exp δ * T.ρ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (min_le_right ε ξ)) T.hρ.le) hx
  obtain ⟨L,hL⟩ := P.windows_marked (fun _ ↦ False) T.hC T.hρ
    (one_lt_exp_iff.mpr hd) ht T.bad T.conditional
  obtain ⟨p,hp,hf⟩ := hL.tails
  obtain ⟨ν,hν,hs,hb⟩ := Tree.Avoidance.exists_surviving_law _ hL.split hL.inflation p hp hf
  refine ⟨ν,hν,hs.mono (fun ω hω ↦ hT L ω hω),?_⟩
  intro n v
  have hc : {ω | flat ω n = v} = cyl (List.ofFn v) := by
    ext ω
    change flat ω n = v ↔ word ω (List.ofFn v).length = List.ofFn v
    rw [List.length_ofFn,flat_word,List.ofFn_inj]
  rw [hc,measureReal_def]
  have hm := hb (List.ofFn v)
  change ν _ ≤ ENNReal.ofReal
    (exp δ ^ (List.ofFn v).length * P.mass (fun _ ↦ False) (List.ofFn v)) at hm
  have hn : 0 ≤ ∏ i, P.free (v i) := Finset.prod_nonneg (fun _ _ ↦ (P.pos _).le)
  rw [List.length_ofFn,flat_mass,← exp_nat_mul,mul_comm (n:ℝ)] at hm
  apply (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (exp_pos _).le hn) hm).trans
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (min_le_left ε ξ) (Nat.cast_nonneg n))) hn

end Plant


end Radial

end PMix.Fixed
