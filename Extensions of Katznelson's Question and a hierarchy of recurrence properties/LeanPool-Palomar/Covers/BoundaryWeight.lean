module
public import Covers.ParityMatch
public import Covers.DigitStep

/-! From the mixed-radix digits to two interpolation pairs. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies

variable {ε : ℝ} {q u v a k : ℤ}

theorem normalized (hq : 0 < q) (hu : 0 ≤ u) (hl : u < q) :
    0 ≤ (u:ℝ)/q ∧ (u:ℝ)/q ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity : (0:ℝ) < q)).mpr (by exact_mod_cast hl.le)⟩

theorem linear_weight (hq : 0 < q) (hu : 0 ≤ u) (hl : u < q)
    (hv : 0 ≤ v) (hm : v < q) (hs : -1 ≤ k ∧ k ≤ 1)
    (he : v = u + a - q*k) (ha : ((|a|:ℤ):ℝ) / (q:ℝ) ≤ ε) :
    Bridge ε ((u:ℝ)/q) ((v:ℝ)/q) k := by
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  have hp := (div_le_iff₀ hr).mp ha
  have h₁ : -(ε * q) ≤ (a:ℝ) ∧ (a:ℝ) ≤ ε * q :=
    abs_le.mp (by simpa only [Int.cast_abs] using hp)
  refine ⟨normalized hq hu hl,normalized hq hv hm,hs,?_,?_,?_⟩
  · rintro rfl
    rw [← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr,abs_le]
    have e : (v:ℝ) = u + a := by exact_mod_cast (by simpa using he : v = u + a)
    constructor <;> linarith
  · rintro rfl
    have h₂ : (v:ℝ) = u + a - q := by exact_mod_cast (by simpa using he : v = u + a - q)
    have h₃ : (0:ℝ) ≤ v := by exact_mod_cast hv
    have h₄ : (u:ℝ) < q := by exact_mod_cast hl
    rw [sub_le_comm (a := (1:ℝ)),le_div_iff₀ hr,div_le_iff₀ hr]
    constructor <;> linarith
  rintro rfl
  have h₂ : (v:ℝ) = u + a + q := by exact_mod_cast (by simpa using he : v = u + a + q)
  have h₃ : (0:ℝ) ≤ u := by exact_mod_cast hu
  have h₄ : (v:ℝ) < q := by exact_mod_cast hm
  rw [sub_le_comm (a := (1:ℝ)),le_div_iff₀ hr,div_le_iff₀ hr]
  constructor <;> linarith

end Katznelson.FourCopies
end
