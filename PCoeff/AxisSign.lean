module

public import PCoeff.AxisLead
public import PCoeff.AxisCollect

/-! # Eventual trichotomy for polynomial germs -/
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
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}

variable {l r : ℕ × ℕ} {f g : ℝ → ℝ} {U V : ℝ → Prop}

structure Slice (K η : ℝ) : Prop where
  pos : 0 < K
  prop : 0 ≤ η
  clear : Clear η

theorem Slice.sign (s : Slice K η) (hf : Poly K η f) :
    (∀ᶠ u in 𝓝[>] (0:ℝ), f u < 0) ∨ (∀ᶠ u in 𝓝[>] (0:ℝ), f u = 0) ∨
      (∀ᶠ u in 𝓝[>] (0:ℝ), 0 < f u) := by
  obtain ⟨S,d,hd,he⟩ := hf.collect
  rcases S.eq_empty_or_nonempty with h|h
  · exact Or.inr (Or.inl (by simpa [h] using he))
  obtain ⟨l,hl,hm⟩ := Finset.exists_max_image S (degree η) h
  have ht := leading s.pos s.prop s.clear S d hl hm
  rcases lt_or_gt_of_ne (hd l hl) with hn|hp
  · left
    filter_upwards [ht.eventually (gt_mem_nhds hn),he,unit_small] with u hu hv hw
    rw [hv]
    exact neg_of_div_neg_left hu ((mono_rate s.pos s.prop l).1 u hw.1).le
  right;right
  filter_upwards [ht.eventually (lt_mem_nhds hp),he,unit_small] with u hu hv hw
  rw [hv]
  exact (div_pos_iff_of_pos_right ((mono_rate s.pos s.prop l).1 u hw.1)).mp hu

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
