module

public import PCoeff.LochRefute
public import PCoeff.LochQualified

/-! # From a price obstruction to geometric summability -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

namespace Loch
variable {I F Z H₀ : Finset (Fin k)} {b₀ B₀ : ℝ}

variable {N : ℕ} {L : Tags k N}


theorem saving (h : Qualified p w x z Q R u)
    (hr : Readout p w x z Q R u G K)
    (hK : 0 < K) (hu : 0 < u) (hu' : u ≤ 1)
    (hq : ∀ m, 0 < Q m) (hb : 0 ≤ b)
    (hd : Billed p w G X (depth K Q) ∅ b)
    (hg : Graded L (scaled (near u Q) u Q)) :
    Paid p w G X (depth K Q) ((1/2:ℝ)^N*(b*u)) := by
  by_contra hn
  have he : Price p w G X Q K b (2^N) u := by
    refine ⟨hK,hd,hb,hq,one_le_pow₀ (by norm_num),hu,hu',?_⟩
    intro a ha
    by_contra! he
    obtain ⟨S,hs⟩ := ha
    apply hn
    apply hs.paid
    have hh : a ≤ u / 2^N := (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
    apply le_trans (mul_le_mul_of_nonneg_left hh hb)
    rw [div_pow,one_pow]
    exact le_of_eq (by ring)
  obtain ⟨hh,hg'⟩ := h hr he
  exact refute hg' hh hu hu' hq hg

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
