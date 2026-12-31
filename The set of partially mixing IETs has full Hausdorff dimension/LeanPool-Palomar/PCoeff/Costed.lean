module

public import PCoeff.Tariff
public import PCoeff.PrefixWeight

/-! # Weights of arbitrary sampled segments -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Site
variable {D : ι → Site α} {e : ι → ℝ} {x : Choices D} {l : List ι}


variable [DecidableEq ι] [Fintype ι] {A : ℝ}

def sample (D : ι → Site α) : Law (Choices D) := Independent.law (laws D)
def cut (D : ι → Site α) (l : List ι) : Cut (sample D) := Independent.cut (laws D) l.toFinset

theorem cut_weight (D : ι → Site α) (l : List ι) (x : Choices D) :
    (cut D l).weight x = cost D x l := Independent.weight (laws D) l.toFinset x

theorem single_prob (D : ι → Site α) (l : List ι) (x : Choices D) :
    (sample D).prob {y | run D y l = run D x l} = cost D x l := by
  have he : {y | run D y l = run D x l} = {y | Independent.agree l.toFinset x y} := by
    ext y
    simp only [Set.mem_ofPred_eq,run_eq,Independent.agree,List.mem_toFinset]
    exact ⟨fun h i hi ↦ (h i hi).symm,fun h i hi ↦ (h i hi).symm⟩
  rw [he]
  exact Independent.prob_agree (laws D) l.toFinset x

theorem Tariff.probability (h : Tariff D G p e) (hl : l.Nodup) (ha : exp (∑ i, e i) ≤ A)
    (w : Word α (depth D l)) :
    (sample D).prob {y | run D y l = w} ≤ A * G.wt p w := by
  by_cases hw : ∃ x, run D x l = w
  · obtain ⟨x,rfl⟩ := hw
    rw [single_prob]
    exact (h.any x hl).trans (mul_le_mul_of_nonneg_right ha (G.wt_pos _ _).le)
  have he : {y | run D y l = w} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun y hy ↦ hw ⟨y,hy⟩
  have hh := mul_nonneg ((exp_pos _).le.trans ha) (G.wt_pos p w).le
  simpa [he,Law.prob] using hh

end Site

end Radial

end PMix.Fixed
