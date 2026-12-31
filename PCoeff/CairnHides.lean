module

public import PCoeff.CairnPaid

/-! # Large uncovered mass at short poles, uniformly in the choice of cut -/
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

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Cairn
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}

open Riding.Spray
variable {d₁ : ℝ}


def Hides (T : Shining π) (a B R u : ℝ) (J N : ℕ) (X z : Space k) :=
  ∀ {H : Block T.row T.L T.R 1} {x f : Space k}, X = widthMap H x →
    x ∈ slice T.R → z ∈ inlet T.row T.L → Wins H u x z f →
    ∀ {d}, d = |T.row.jump X ⬝ᵥ f| → 0 < d →
    ∀ {q M y i}, Column T X z d a u N q M y i →
    |q.jump y i| *height q (undo M z) i ≤ B*u →
    ¬ Sparse T X z q M y i J (R*u)

theorem fee_pos' (hR : 0 < R) (J N : ℕ) : 0 < fee R J N := by
  unfold fee Riding.Spray.budget
  positivity

theorem hides (hg : Gauge T a K) (hC : 0 ≤ C₁) (hR : 0 < R)
    (hJ : 12 ≤ J₀) (hn : k*J₀ < N₀) :
    ∀ᶠ r in usual T, Hides T a C₁ R r.1 J₀ N₀ r.2.1 r.2.2 := by
  have hp := fee_pos' hR J₀ N₀
  let b := fee R J₀ N₀
  let D := C₁/(b*(Speed.length T.L)⁻¹)
  have hb : 0 < b := hp
  have hv := fee_pos T.cut
  have hD : 0 ≤ D := div_nonneg hC (mul_pos hb hv).le
  have hi : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun u : ℝ ↦ (N₀+1)*(wallRate T*u)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hi.const_mul (wallRate T)).const_mul ((N₀:ℝ)+1)
  filter_upwards [entrants T,guarding hg hb hD,Swell.first unit_small T,
    Swell.first (hh.eventually (gt_mem_nhds T.small)) T]
  rintro ⟨u,X,z⟩ he hG hu hB H x f rfl hx hz hf d hs hd q M y i hc hl hT
  have ht := he hz (width_apply T.cut H hx).1
  have hw := rate_bound ht hu.1.le hf.2 rfl
  have hr : d ≤ wallRate T*u := by
    rw [hs]
    exact (le_add_of_nonneg_right (show 0 ≤ volumeLoss T.row (widthMap H x) f
      (T.row.jump (widthMap H x) ⬝ᵥ f) from measureReal_nonneg)).trans hw
  have hm := (mul_le_mul_of_nonneg_left hr (show 0 ≤ (N₀:ℝ)+1 by positivity)).trans hB.le
  have h₁ := (hc.paid hg hx ht hf hs hu.1.le hd hm hJ hn R hT hG hD).2
  have h₂ := (area_normal T.cut T.standard ht.wide ht.tall).1
  have hlen : 0 < Speed.length T.L := inv_pos.mp hv
  refine (h₁.trans_le hl).not_ge ?_
  calc C₁*u = D*((b*u)*(Speed.length T.L)⁻¹) := by unfold D; field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
         (mul_pos hb hu.1).le) hD

end Cairn

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
