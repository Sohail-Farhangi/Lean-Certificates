module

public import PCoeff.BirchContest

/-! # The fast-sweep alternative outside a negligible family -/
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
namespace Birch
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

open Cairn Traverse.Bank.Trove
variable {b₂ b₃ : ℝ}

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}

open Riding.Glen
variable {r₁ : Rows (Fin k)}

open Riding.Alto


def Race (T : Shining π) (a δ B Q U A u : ℝ) (N : ℕ) (X z : Space k) :=
  ∀ {H : Block T.row T.L T.R 1} {x f : Space k}, X = widthMap H x →
    x ∈ slice T.R → z ∈ inlet T.row T.L → Wins H u x z f → Pin H x z f δ →
    ∀ {d}, d = |T.row.jump X ⬝ᵥ f| → δ ≤ d*(height T.row z ⬝ᵥ f) →
    ∃ M, M <+: spell H ∧ Contest T X z d u a B Q U A (height T.row z ⬝ᵥ f) N M

theorem division (hg : Gauge T a K) (hδ : 0 < δ)
    (hB : 2 ≤ B₀) (hB' : 2/δ ≤ B₀) (hQ : wallRate T ≤ Q₀) (b : ℝ) :
    ∃ (N : ℕ) (A U : ℝ), k < N ∧ k*B₀ ≤ N ∧ 0 < A ∧ b ≤ U ∧
      16*need N*Q₀ ≤ U ∧
      ∀ᶠ r in usual T, Race T a δ B₀ Q₀ U A r.1 N r.2.1 r.2.2 := by
  obtain ⟨N,A,U,hN,hA,hU,hU',hh⟩ := Bower.division hg hδ
    (one_le_two.trans hB) hB' hQ (max b (cutoff T))
  have hk : k < N := by
    have h₀ : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by have := hg.size; omega)
    exact_mod_cast (lt_of_lt_of_le (lt_mul_of_one_lt_right h₀ (one_lt_two.trans_le hB)) hN)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hU
  refine ⟨N,A,U,hk,hN,hA,h₁,hU',?_⟩
  have hi : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu' (a : ℝ) : Tendsto (fun u : ℝ ↦ a*u) (𝓝[>] 0) (𝓝 0) := by
    simpa using hi.const_mul a
  filter_upwards [entrants T,hh,Swell.first unit_small T,
    Swell.first (hi.eventually (gt_mem_nhds (show (0:ℝ) < 1/20 by norm_num))) T,
    Swell.first ((hu' U).eventually (gt_mem_nhds hA)) T,
    Swell.first ((hu' (wallRate T)).eventually (gt_mem_nhds T.small)) T]
  rintro ⟨u,X,z⟩ he hC hu hu' ha hw H x f rfl hx hz hf hp d hs ht
  have he' := he hz (width_apply T.cut H hx).1
  obtain ⟨M,hM,hF⟩ := hC rfl hx hz hf hp hs ht
  have h₀ := rate_bound he' hu.1.le hf.2 rfl
  rw [← hs] at h₀
  have hd : 0 < d := lt_of_le_of_ne (by rw [hs]; exact abs_nonneg _) (by
    rintro rfl; rw [zero_mul] at ht; exact hδ.not_ge ht)
  have hd' := ((le_add_of_nonneg_right (show 0 ≤ volumeLoss T.row (widthMap H x) f
    (T.row.jump (widthMap H x) ⬝ᵥ f) from measureReal_nonneg)).trans h₀).trans hw.le
  exact ⟨M,hM,contest hg.solitary he' hf hs hd hd' hk ⟨hu.1.le,hu'.le⟩
    (pos_of_mul_pos_right (hδ.trans_le ht) hd.le) hp (zero_le_two.trans hB) hB' h₂ ha.le hF⟩

end Birch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
