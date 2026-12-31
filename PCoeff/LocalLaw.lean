module

public import PCoeff.LocalReverse

/-! # Uniform survivors with cylinder loss at most one nat per symbol -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed.LocalTest

open PMix.Tree PMix.Window Real Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Dictionary ι}
  {E F : ℕ → List ι → Prop}

theorem weight (P : Dictionary ι) (w : List ι) :
    P.mass (fun _ ↦ False) w = (w.map P.free).prod := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i ih => simp [ih,Dictionary.step]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

def Budget (P : Dictionary ι) (μ : Measure (ℕ → ι)) :=
  ∀ w : List ι, μ (cyl w) ≤ ENNReal.ofReal (exp w.length * (w.map P.free).prod)

theorem law (h : Scarce P E) :
    ∃ μ : Measure (ℕ → ι), IsProbabilityMeasure μ ∧ Budget P μ ∧
      ∃ N : ℕ, ∀ᵐ ω ∂μ, ∀ n ≥ N, ∀ b : ℕ, ¬ E n (segment ω b n) := by
  obtain ⟨T,N,hT⟩ := RareTest.tests h
  obtain ⟨ξ,hξ,hξ',he⟩ := choose_inflation T.hρ T.decay
  obtain ⟨L,hL⟩ := P.windows_marked _ T.hC T.hρ
    (Real.one_lt_exp_iff.mpr hξ) he T.bad T.conditional
  obtain ⟨p,hp,hc⟩ := hL.tails
  obtain ⟨μ,hm,hs,hb⟩ := Tree.Avoidance.exists_surviving_law _ hL.split hL.inflation p hp hc
  refine ⟨μ,hm,?_,max N (L+1),?_⟩
  · intro w
    apply (hb w).trans
    apply ENNReal.ofReal_le_ofReal
    change exp ξ ^ w.length * P.mass (fun _ ↦ False) w ≤ _
    rw [← weight,← exp_nat_mul]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hξ'.le)) (P.mass_nonneg _ _)
  · filter_upwards [hs] with ω hω n hn b he'
    have hu := hω (b+n) b (by rw [length_word]; omega)
    apply hu
    left
    rw [hT,word_add]
    have hh := after_append (fun _ ↦ E) N L (word ω b) (segment ω b n)
    rw [length_word,seg_len] at hh
    exact hh.mpr ⟨by omega,by omega,he'⟩

end PMix.Fixed.LocalTest
