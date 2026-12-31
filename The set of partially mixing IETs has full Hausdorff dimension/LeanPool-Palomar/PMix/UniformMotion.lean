module

public import PMix.MoveSet
public import PMix.RegularErgodic

/-! # A quantitative rigidity obstruction on the original probability space -/
@[expose] public section
noncomputable section
open PMix.Motion PMix.Cuts Set MeasureTheory Filter
open scoped Topology Classical
namespace PMix

def moves (T : ℝ → ℝ) (E : Set ℝ) (j : ℕ) := μ.real (failAt T (flag E) j)

def UniformMotion (T : ℝ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ ε > 0, ∀ E : Set ℝ, MeasurableSet E → ∀ j : ℕ,
    e < moves T E j → ∀ᶠ q : ℕ in atTop, ε < moves T E q

theorem moves_positive {T : ℝ → ℝ} (hT : Ergodic T μ)
    {E : Set ℝ} (he : MeasurableSet E) (h : μ E ≠ 0) (h' : μ Eᶜ ≠ 0) :
    0 < moves T E 1 := by
  apply lt_of_le_of_ne measureReal_nonneg
  intro hh
  have hm : μ (failAt T (flag E) 1) = 0 := by
    by_contra hn
    exact ((measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hn) hh.symm

  have ha : T ⁻¹' E =ᵐ[μ] E := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hm] with t ht
    change ¬ flag E (T t) ≠ flag E t at ht
    apply propext
    change T t ∈ E ↔ t ∈ E
    by_cases h₁ : T t ∈ E <;> by_cases h₂ : t ∈ E <;> simp [flag,h₁,h₂] at ht ⊢
  exact (hT.measure_self_or_compl_eq_zero he.nullMeasurableSet ha).elim h h'

theorem UniformMotion.mild {T : ℝ → ℝ} (hm : UniformMotion T) (hT : Ergodic T μ)
    {E : Set ℝ} (he : MeasurableSet E) (h : μ E ≠ 0) (h' : μ Eᶜ ≠ 0) :
    ∃ ε > 0, ∀ᶠ q : ℕ in atTop, ε < moves T E q := by
  have hr := moves_positive hT he h h'
  obtain ⟨ε,hε,hp⟩ := hm _ (half_pos hr)
  exact ⟨ε,hε,hp E he 1 (half_lt_self hr)⟩

namespace Reversal

theorem regular_motion {n : ℕ} {x : Wedge.Row (n+2)} (hx : x ∈ regularParameters n) :
    UniformMotion (exchange (evenOrder n) x) := by
  obtain ⟨_,_,_,_,_,_,_,⟨P⟩⟩ := chain_exists hx
  exact fun _ he ↦ P.move_set he

end Reversal
end PMix
