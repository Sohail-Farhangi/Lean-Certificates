module

public import PCoeff.ClockAbsolute

/-! # Choosing an original order that annihilates the full radical -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}


theorem get_absolute (hr : Standard r) :
    ∃ p : Rows (Fin k), p.Valid ∧ Absolute p ∧ Reach r p ∧ Reach p r ∧ p.top = r.top := by
  obtain ⟨hr,i,j,U,V,hij,ht,hb⟩ := hr
  have hV : j ∉ V := by
    have hh := hr.2.1
    rw [hb] at hh
    exact fun h ↦ (List.nodup_cons.mp hh).1 (List.mem_append_left _ h)
  let p : Rows (Fin k) := ⟨(i::U) ++ [j],j::i::V⟩
  have hw : Walk r (arrows .top j [i]) p := by
    have he : r = orient .top ((i::U)++[j]) (j::(V++[i])) := by
      cases r
      exact congrArg₂ Rows.mk ht hb
    rw [he]
    simpa [p,orient] using walk_run .top j (i::U) [] V [i] (by simp) hV
      (by simp [Ne.symm hij])
  have hp := (show Reach r p from ⟨_,hw⟩).valid hr
  exact ⟨p,hp,after_top hp hij rfl rfl,⟨_,hw⟩,hw.reverse,ht.symm⟩

end Clock

end PMix.Fixed
