module

public import PCoeff.GleamEnds

/-! # All horizontal and area restrictions in a limiting fan -/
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

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}


theorem globe_crop (L : Fan p i j w) (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (hu : 0 < u) (a : ℝ) :
    diced i (globe p i j w) a u ⊆ crystal p i j w a u := by
  rintro ⟨x,z⟩ ⟨h,hx⟩
  have hj := (globe_ends L hk ho hu h).2
  obtain ⟨⟨hp,hz⟩,⟨⟨hc,_⟩,h₀⟩,hw⟩ := h
  exact ⟨⟨hp,interior_subset hz,h₀.2,hc,hw,hj,hx⟩,hz⟩

theorem Corner.main (h : Corner F₀ b₀ u₀) (L : Fan p i j w) (hδ : 0 < δ)
    (hx : flat i j w x) (hi : 0 < z i) :
    ∀ᶠ t in F₀,
      let X := stretch j w (b₀ t) (u₀ t) x
      let m := loadAt p i j w (b₀ t) (u₀ t) x z
      X j < X i ∧ X i ≤ δ * X w ∧ 0 < m ∧ u₀ t * m < z i * X i ∧ m < 2 * (z i * X w) := by
  have hw := hx.1 w
  have hm := hx.1 i
  have hg : 0 < basisFee i w x z := by unfold basisFee; positivity
  have hl := h.area L x z
  have hr := (h.rel.mul_const (x j)).eventually (gt_mem_nhds (show 0*x j < x i by simpa))
  have hs := (h.lim.mul_const (x i)).eventually (gt_mem_nhds (show 0*x i < δ*(2*x w) by
    rw [zero_mul]; positivity))
  have ht := (h.rel.mul hl).eventually (gt_mem_nhds
    (show 0*basisFee i w x z < z i * x i by rw [zero_mul]; positivity))
  have hu := hl.eventually (gt_mem_nhds (show basisFee i w x z < 2*(z i*(2*x w)) by
    unfold basisFee at hg ⊢; linarith))
  filter_upwards [hr,hs,ht,hu,hl.eventually (lt_mem_nhds hg)] with t hr hs ht hu hp
  simp only [stretch_at,ratios,L.ne,L.apart.1,L.apart.2.symm,↓reduceIte]
  refine ⟨?_,hs.le,hp,?_,hu⟩
  · rw [div_mul_eq_mul_div,div_lt_iff₀ (h.pos t),mul_comm (x i)] at hr
    exact hr
  rw [div_mul_eq_mul_div,div_lt_iff₀ (h.pos t),mul_assoc,mul_comm (x i)] at ht
  exact ht

end Strand

end Hinge

end Prism
end PMix.Fixed
