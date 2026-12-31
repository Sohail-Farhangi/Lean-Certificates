module

public import PCoeff.GateExcess

/-! # Removing the enlargement after taking the upper limit -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled


theorem shrink (k : ℕ) {c b : ℝ} (h : c < b) :
    ∃ K : ℝ, 1 < K ∧ c * K^(k-1) + (K-1) < b := by
  have H : Tendsto (fun K : ℝ ↦ K) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have H' := ((H.pow (k-1)).const_mul c).add (H.sub_const 1)
  simp only [one_pow,mul_one,sub_self,add_zero] at H'
  exact (eventually_mem_nhdsWithin.and (H'.eventually (gt_mem_nhds h))).exists

theorem of_excess (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hf : Solitary T.row)
    (hx : SmallExcess T) :
    Tendsto (hitRatio T) (𝓝[>] 0) (𝓝 (coefficient T.row T.L T.R)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    obtain ⟨ρ,hρ,hM⟩ := exp_moment T.cut T.standard
    obtain ⟨δ,hδ,h₁,h₂,h₃⟩ := cutoff T.cut T.small
    have hw := windows_limit T.cut T.standard T.clean (by omega) hf
      (fun h ↦ h.full_signal T.standard (by omega) hf) hρ hM hδ h₃
    filter_upwards [unit_small,hw.eventually (lt_mem_nhds hb)] with u hu h
    exact h.trans_le (div_le_div_of_nonneg_right
      (windows_le hk ht hf hδ h₁ h₂ _ _) (scale_pos k hu).le)
  intro b hb
  obtain ⟨K,hK,hb'⟩ := shrink k hb
  have hp := zero_lt_one.trans hK
  have hv := ((expected_limit T.standard (by omega) hf T.L T.R).comp (dilate hp)).mul
    (regular_scale k hp)
  filter_upwards [loose_upper hk ht hf hx hK,
    (hv.add_const (K-1)).eventually (gt_mem_nhds hb')] with u hu hb
  exact hu.trans_lt hb

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
