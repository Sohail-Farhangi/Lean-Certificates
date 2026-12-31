module

public import PCoeff.PositiveCut

/-! # The empty-word convention and the logarithmic pressure roof -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)


def roof (n : ℕ) (w : Block r A J n) : ℝ :=
  if n = 0 then 0 else log (Speed.length (spell w))

theorem roof_zero (w : Block r A J 0) : roof 0 w = 0 := ite_eq_left rfl

theorem roof_poslen (w : Block r A J n) (hn : 0 < n) :
    roof n w = log (Speed.length (spell w)) := ite_eq_right hn.ne'

namespace Cut
include C

theorem log_pos : 0 < log (k:ℝ) := Real.log_pos C.large

theorem linear (w : Block r A J n) : n * log (k:ℝ) ≤ roof n w := by
  rcases n with _|n
  · rw [roof_zero,Nat.cast_zero,zero_mul]
  rw [roof_poslen _ (by omega),← Real.log_pow]
  exact Real.log_le_log (pow_pos (zero_lt_one.trans C.large) _) (C.growth w)

theorem loss_nn : 0 ≤ log (Speed.length A) :=
  Real.log_nonneg (C.large.le.trans (Speed.length_ge A))

theorem add (u : Block r A J n) (w : Block r A J m) :
    roof (n+m) (Fin.append u w) ≤ roof n u + roof m w ∧
    roof n u + roof m w ≤ roof (n+m) (Fin.append u w) + log (Speed.length A) := by
  have : NeZero k := C.ne
  by_cases he : n = 0
  · subst n
    simp only [roof,spell_append,spell_nil,List.nil_append,zero_add,↓reduceIte]
    exact ⟨le_rfl,le_add_of_nonneg_right C.loss_nn⟩
  by_cases hf : m = 0
  · subst m
    simp only [roof,spell_append,spell_nil,List.append_nil,add_zero,↓reduceIte]
    exact ⟨le_rfl,le_add_of_nonneg_right C.loss_nn⟩
  rw [roof_poslen _ (by omega),roof_poslen u (by omega),roof_poslen w (by omega),
    spell_append,← log_mul (Speed.length_pos _).ne' (Speed.length_pos _).ne',
    ← log_mul (Speed.length_pos _).ne' (Speed.length_pos _).ne']
  refine ⟨log_le_log (Speed.length_pos _) (Speed.length_upper (C.loop w) _),
    log_le_log (mul_pos (Speed.length_pos _) (Speed.length_pos _)) ?_⟩
  obtain ⟨t,ht⟩ := spelling u (by omega)
  rw [ht]
  exact Speed.length_lower (C.loop w) C.left C.lp _

end Cut

end Return

end PMix.Fixed
