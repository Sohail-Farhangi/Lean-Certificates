module

public import PCoeff.MosaicTranslate

/-! # Repeating a measurable set on successive periods -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}


def repeatSet (d : ℝ) (G : Set ℝ) := ⋃ b : ℕ, (fun t ↦ t-b*d) ⁻¹' G

theorem measurable_repeat (d : ℝ) (hg : MeasurableSet G) :
    MeasurableSet (repeatSet d G) :=
  MeasurableSet.iUnion fun _ ↦ hg.preimage (by fun_prop)

theorem select_period (hd : 0 < d) (ht : 0 ≤ t) :
    ∃ (b : ℕ) (u : ℝ), u ∈ Ico 0 d ∧ t = u + b*d := by
  refine ⟨⌊t/d⌋₊,t-⌊t/d⌋₊*d,⟨sub_nonneg.mpr ((le_div_iff₀ hd).mp
    (Nat.floor_le (div_nonneg ht hd.le))),?_⟩,(sub_add_cancel _ _).symm⟩
  linarith only [(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t/d))]

theorem mem_repeat (hg : G ⊆ Ico 0 d) (ht : t ∈ Ico 0 d) (b : ℕ) :
    t+b*d ∈ repeatSet d G ↔ t ∈ G := by
  rw [repeatSet,mem_iUnion]
  constructor
  · rintro ⟨j,hj⟩
    change t+b*d-j*d ∈ G at hj
    have hd := ht.1.trans_lt ht.2
    have hx := hg hj
    rcases lt_trichotomy j b with h|rfl|h
    · have hu : (j:ℝ)+1 ≤ b := by exact_mod_cast (Nat.succ_le_of_lt h)
      linarith only [ht.1,hx.2,mul_le_mul_of_nonneg_right hu hd.le]
    · rwa [add_sub_cancel_right] at hj
    · have hu : (b:ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt h)
      linarith only [ht.2,hx.1,mul_le_mul_of_nonneg_right hu hd.le]
  exact fun hh ↦ ⟨b,by simpa using hh⟩

end Mosaic

end PMix.Fixed
