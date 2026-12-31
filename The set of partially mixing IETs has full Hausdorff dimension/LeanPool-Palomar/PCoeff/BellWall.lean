module

public import PCoeff.BellNarrow

/-! # No broad terminal column can cover all but a controlled remnant -/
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
namespace Bell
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

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Spark
variable {u₁ u₂ : ℝ} {v₁ v₂ : Space k}

open Ember Glow
variable {κ : ℝ}

open Flare
variable {B' F' : ℝ}

open Riding.Ports
variable {ε : ℝ}


open Cairn

def Wall (T : Shining π) (a δ R u : ℝ) (J N : ℕ) (X z : Space k) :=
  ∀ {H : Block T.row T.L T.R 1} {x f : Space k}, X = widthMap H x →
    x ∈ slice T.R → z ∈ inlet T.row T.L → Wins H u x z f → Pin H x z f δ →
    ∀ {d}, d = |T.row.jump X ⬝ᵥ f| → δ ≤ d*(height T.row z ⬝ᵥ f) →
    ∀ {q M y i}, Column T X z d a u N q M y i →
    ¬ Sparse T X z q M y i J (R*u)

theorem wall (hg : Gauge T a K) (hδ : 0 < δ) (hR : 1 ≤ R)
    (hJ : 12 ≤ J₀) (hn : k*J₀ < N₀) (hN : reach T δ ≤ 16*need N₀) :
    ∀ᶠ r in usual T, Wall T a δ R r.1 J₀ N₀ r.2.1 r.2.2 := by
  have hb := fee_pos' (zero_lt_one.trans_le hR) J₀ N₀
  have hb' : 1 ≤ Cairn.fee R J₀ N₀ := hR.trans (le_add_of_nonneg_right (by positivity))
  have hi : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun u : ℝ ↦ (N₀+1)*(wallRate T*u)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hi.const_mul (wallRate T)).const_mul ((N₀:ℝ)+1)
  filter_upwards [entrants T,guarding hg hb le_rfl,Bell.high hg hb' hδ,Swell.first unit_small T,
    Swell.first (hh.eventually (gt_mem_nhds T.small)) T]
  rintro ⟨u,X,z⟩ he hG hH hu hB H x f rfl hx hz hf hp d hs hh' q M y i hc hT
  have ht := he hz (width_apply T.cut H hx).1
  have hw := rate_bound ht hu.1.le hf.2 rfl
  have hr : d ≤ wallRate T*u := by
    rw [hs]
    exact (le_add_of_nonneg_right (show 0 ≤ volumeLoss T.row (widthMap H x) f
      (T.row.jump (widthMap H x) ⬝ᵥ f) from measureReal_nonneg)).trans hw
  have hm := (mul_le_mul_of_nonneg_left hr (show 0 ≤ (N₀:ℝ)+1 by positivity)).trans hB.le
  have hd : 0 < d := (lt_of_le_of_ne (by rw [hs]; exact abs_nonneg _) (by
    rintro rfl; rw [zero_mul] at hh'; exact hδ.not_ge hh'))
  have h₁ := (hc.paid hg hx ht hf hs hu.1.le hd hm hJ hn R hT hG le_rfl).1
  have h₂ := (mul_le_mul_of_nonneg_right hN hd.le).trans hc.broad
  rw [hs] at hh' h₂
  exact (Bell.narrow hH ht hx hf hp hh' hc.path hc.widths h₁).not_ge h₂

end Bell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
