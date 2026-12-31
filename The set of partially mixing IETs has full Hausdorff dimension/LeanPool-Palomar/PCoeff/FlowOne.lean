module

public import PCoeff.FlowRealize
public import PCoeff.TraverseRate
public import PCoeff.TraverseWide

/-! # A small shift cannot hit a full label within one roof -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


theorem far_label (hp : p.Valid) (hx : ∀ i, 0 < x i) (hd : 0 < d) (hz : ∀ i, d ≤ height p z i)
    (ht : height p z ⬝ᵥ f < height p z i + d)
    (hs : |p.jump x ⬝ᵥ f| < |p.jump x i|) :
    x i ≤ missed p x f := by
  have he : piece p.top x i ⊆ fails p x f := by
    intro a ha
    refine ⟨piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hx i ha,?_⟩
    rintro ⟨b,U,hn,hu,hf⟩
    rw [← roof_eq hp hf] at ht
    cases U with
    | nil => contradiction
    | cons j U =>
      rw [follows] at hu
      obtain rfl := piece_unique hx ha hu.1 (hp.2.2 i).1 (hp.2.2 j).1
      cases U with
      | nil =>
        rw [← jump_eq hp hf,show p.jump x ⬝ᵥ vector [i] = p.jump x i by
          simp [vector,dotProduct,visits]] at hs
        exact lt_irrefl _ hs
      | cons j U =>
        change cost (height p z) (i::j::U) < _ at ht
        rw [show i::j::U = [i]++([j]++U) from rfl,cost_add,cost_add,cost_one,cost_one] at ht
        exact ht.not_ge (add_le_add le_rfl ((hz j).trans (le_add_of_nonneg_right
          (cost_nn (fun o ↦ hd.trans_le (hz o)) _))))
  rw [← part_length p.top hx i]
  exact measureReal_mono he (measure_ne_top_of_subset sdiff_subset (finite_base _))

end Traverse
end PMix.Fixed
