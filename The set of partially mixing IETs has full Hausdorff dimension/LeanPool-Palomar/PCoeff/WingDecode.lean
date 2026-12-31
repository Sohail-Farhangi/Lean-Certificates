module

public import PCoeff.WingTrail

/-! # Identifying the ordinary-word tests with height trajectory hits -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {k : ℕ} {π : Equiv.Perm (Fin k)} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

open Matrix
open scoped Matrix
variable {v : Row S.base.dim}

variable {H : ℕ → Row S.base.dim} {o b e d a l : ℕ} {t B η : ℝ}

theorem clip_len (Y : ℤ → Box S) (s : ℤ) (m : ℕ) : (clip Y s m).length = m :=
  length_word _ _

theorem clip_take (Y : ℤ → Box S) (s : ℤ) (h : j ≤ m) :
    (clip Y s m).take j = clip Y s j := by
  rw [← Nat.add_sub_of_le h,clip_add]
  simpa only [clip_len] using (show (clip Y s j ++ clip Y (s+j) (m-j) : List (Box S)).take (clip Y s j).length = clip Y s j from @List.take_left _ (clip Y s j) (clip Y (s+j) (m-j)))

theorem decode {w : List W.alphabet} (he : clip Y s m = w.map W.item) :
    prod Y s m = multiply (S.base.bundle W.item) w := by
  rw [prod,he,multiply,List.map_map]
  rfl

theorem hits_read {w : List W.alphabet} (he : clip Y s m = w.map W.item)
    (h : Trail Y s H b m) (η t : ℝ) :
    hits H η t b m = Window.visits (S.base.bundle W.item) η (H b) t w m := by
  ext j
  simp only [hits,Window.visits,Finset.mem_filter,Finset.mem_range]
  refine and_congr_right fun hj ↦ ?_
  have hu := clip_take Y s hj.le
  rw [he,← List.map_take] at hu
  rw [h.eq hj.le,W.decode hu.symm]
  simp only [away,close,not_exists,not_and,not_le]

end Wings

end Thread

end PMix.Fixed
