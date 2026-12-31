module

public import PCoeff.IncidenceSupply

/-! # A compact transversality criterion for variable tests -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}

variable {P G H : Kernel k} {δ : ℝ}

theorem independent_of_zero (hf : f x ≠ 0) (hz : g x = 0) (hg : g ≠ 0) :
    Indep f g := by
  have he : ∃ v, g v ≠ 0 := by
    by_contra! hm
    apply hg
    ext v
    exact hm v
  obtain ⟨v,hv⟩ := he
  refine ⟨x,(f x) • v - f v • x,hf,?_,?_⟩
  · simp only [map_sub,map_smul,smul_eq_mul]; ring
  simp only [map_sub,map_smul,smul_eq_mul,hz,mul_zero,sub_zero]
  exact mul_ne_zero hf hv

theorem uniform_angle {e : ℕ} (hX : IsCompact X)
    (G : Space e →L[ℝ] Space k →L[ℝ] ℝ) (A : Space k →L[ℝ] Space k)
    (hG : ∀ v, v ≠ 0 → G v ≠ 0) (hB : ∀ x ∈ X, B x (A x) ≠ 0) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ x ∈ X, ∀ v, ‖v‖ = 1 →
      |G v (A x)| ≤ δ → Cross (B x) (G v) M := by
  by_contra! hn
  choose x hx v hv he hc using fun n : ℕ ↦
    hn ((n:ℝ)+1) (shrink^n) (by positivity) (pow_pos shrink_pos _)
  have hu (n) : (x n,v n) ∈ X ×ˢ sphere (0:Space e) 1 :=
    ⟨hx n,by simp [hv]⟩
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,φ,hφ,ht⟩ :=
    (hX.prod (isCompact_sphere _ _)).tendsto_subseq hu
  have ht₁ : Tendsto (fun n ↦ x (φ n)) atTop (𝓝 a) := ht.fst_nhds
  have ht₂ : Tendsto (fun n ↦ v (φ n)) atTop (𝓝 b) := ht.snd_nhds
  have hg := (G.continuous.tendsto b).comp ht₂
  have hh := (apply_lim hg ((A.continuous.tendsto a).comp ht₁)).abs
  have hz : G b (A a) = 0 := abs_nonpos_iff.mp (le_of_tendsto_of_tendsto
    hh ((tendsto_pow_atTop_nhds_zero_of_lt_one shrink_pos.le shrink_lt).comp
      hφ.tendsto_atTop) (Eventually.of_forall fun n ↦ he (φ n)))
  have hb' : b ≠ 0 := by intro e; simp [e] at hb
  have hd := independent_of_zero (hB _ ha) hz (hG _ hb')
  obtain ⟨M,hM⟩ := hd.stable ((B.continuous.tendsto a).comp ht₁) hg
  obtain ⟨n,h₁,h₂⟩ := (hM.and ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually
    (eventually_ge_atTop M))).exists
  exact hc (φ n) (h₁.larger (h₂.trans (le_add_of_nonneg_right zero_le_one)))

end Incidence

end PMix.Fixed
