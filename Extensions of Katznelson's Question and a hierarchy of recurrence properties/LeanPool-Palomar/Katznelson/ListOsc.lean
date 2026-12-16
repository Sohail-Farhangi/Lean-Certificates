module
public import Katznelson.ListAgree

/-! The oscillation on equal observations is attained on a nonempty compact relation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable (f : Stream V → ℝ)

def score (p : Stream V × Stream V) := |f p.1 - f p.2|
def records (t : ℕ) := {p : Stream V × Stream V | Agree t p.1 p.2}
def variation (t : ℕ) := sSup (score f '' records t)

theorem score_cont (hf : Continuous f) : Continuous (score f) :=
  ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs

theorem record_ne (t : ℕ) : (records t).Nonempty := by
  let z : Stream V := fun _ => (((0,fun _ => default),0),fun _ _ => false,fun i => ⟨0,v_pos i⟩)
  exact ⟨(z,z),fun _ _ => rfl⟩

theorem osc_set (hf : Continuous f) (t : ℕ) : IsCompact (score f '' records t) :=
  (agree_closed t).isCompact.image (score_cont f hf)

theorem osc_mem (hf : Continuous f) (t : ℕ) : variation f t ∈ score f '' records t :=
  (osc_set f hf t).sSup_mem ((record_ne t).image _)

theorem osc_pos (hf : Continuous f) (t : ℕ) : 0 ≤ variation f t := by
  obtain ⟨p,_,he⟩ := osc_mem f hf t
  rw [← he]
  exact abs_nonneg _

theorem change_bound (hf : Continuous f) {t : ℕ} {x y : Stream V} (h : Agree t x y) :
    |f x - f y| ≤ variation f t :=
  le_csSup (osc_set f hf t).bddAbove ⟨(x,y),h,rfl⟩

end Katznelson.Refresh
end
