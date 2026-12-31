module

public import PCoeff.LocalDelay

/-! # Localizing a conditional obstruction preserves exponential rarity -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed.LocalTest

open PMix.Tree PMix.Window Real Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Dictionary ι}
  {E F : ℕ → List ι → Prop}

theorem localize {D : List ι → ℕ → List ι → Prop} (h : RareTest P D) (r : ℕ) :
    Scarce P (delay D r) := by
  obtain ⟨C,γ,hc,hg,he⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨C,γ/(r+1),hc,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N*(r+1))] with n hn u
  by_cases h : n = r*(n/(r+1)) + n/(r+1)
  · have hm := (Nat.le_div_iff_mul_le (by omega : 0 < r+1)).mpr hn
    have ha := delayed_bound _ r _ u.length (hN _ hm)
    rw [← h] at ha
    have hb : (n:ℝ) = (r+1:ℝ)*(n/(r+1) : ℕ) := by
      exact_mod_cast (h.trans (Nat.succ_mul _ _).symm)
    convert ha using 3
    rw [hb]
    field_simp
  · simp only [delay,h,false_and,flagOf,ite_false,Trials.const]
    positivity

end PMix.Fixed.LocalTest
