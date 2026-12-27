module
public import Revision.GDelta

/-! Phase neighborhoods form an idempotent filter in the ordered, iterated sense. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


theorem phase_add {f : Phase} (hf : Centered f) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in around, ∀ᶠ s in around, |f (t+s) - rnd (f (t+s))| < δ := by
  let ε := min (δ/2) (1/4)
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [increment hf,(around_iff _).mpr (Witness.Near.test hf he)]
    with t ⟨g,hg,ha⟩ ht
  filter_upwards [ha,(around_iff _).mpr (Witness.Near.test hg he)] with s hs hh
  have hv : |f (t+s) - ((rnd (f t)+rnd (g s):ℤ):ℝ)| < ε+ε := by
    rw [hs,Int.cast_add,abs_lt]
    rw [abs_lt] at ht hh
    constructor <;> linarith
  have h := exact_rnd (hv.trans_le (by unfold ε; linarith [min_le_right (δ/2) (1/4 : ℝ)]))
  rw [h]
  exact hv.trans_le (by unfold ε; linarith [min_le_left (δ/2) (1/4 : ℝ)])

theorem added {P : ℤ → Prop} (h : ∀ᶠ n in around, P n) :
    ∀ᶠ t in around, ∀ᶠ s in around, P (t+s) := by
  obtain ⟨H,hH,hc,δ,hδ,h⟩ := (around_iff _).mp h
  have ha := (eventually_all_finite hH).mpr (fun i hi => phase_add (hc i hi) hδ)
  filter_upwards [ha] with t ht
  filter_upwards [(eventually_all_finite hH).mpr ht] with s hs
  exact h _ hs

end Katznelson.Expressions
end
