module

public import PCoeff.IncidencePatch

/-! # Persistent positive mass on a compact product patch -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}

variable {P G H : Kernel k} {δ : ℝ}


theorem supply [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hs : Scale D ε R) (hX : Cloud μ X D ε R) (hY : Cloud ν Y D ε R)
    (hx : x ∈ μ.support) (hy : y ∈ ν.support)
    (hG : 0 < G x y) (ht : P x y / G x y = t) (ht₀ : 0 < t) (ht₁ : t < V)
    (hB : Triple (pencil P G H t 0) x) (hE : E ∈ 𝓝 x) :
    ∃ X' ⊆ X ∩ E, ∃ Y' ⊆ Y, ∃ α β : Measure (Space k),
      IsFiniteMeasure α ∧ IsFiniteMeasure β ∧ Cloud α X' D ε R ∧ Cloud β Y' D ε R ∧
      ∃ s ∈ Ioo (0:ℝ) V, ∃ M L : ℝ, 0 < L ∧ ∃ n : ℕ,
      ∀ᶠ z : ℝ × ℝ in 𝓝 (s,0), Charged α β X' (pencil P G H z.1 z.2) M L n := by
  obtain ⟨M,a,b,d,C,ha,hb,hd,hC,U,hU,W,hW,hI,hA⟩ := fit ht hG ht₀ ht₁ hB
  obtain ⟨X',hu,α,hα,hα',h₁⟩ := patch hX hx (inter_mem hE hU)
  obtain ⟨Y',hw,β,hβ,hβ',h₂⟩ := patch hY hy hW
  have hp : interiorBand P G X' Y' a b d C :=
    fun x hv y hy ↦ hI _ (hu hv).2.2 _ (hw hy).2
  obtain ⟨s,hs,L,hL,n,hn⟩ := select_level hs h₁ h₂ H hC hd hp
    (hA X' fun _ hx ↦ (hu hx).2.2) (positive_product hα' hβ')
  exact ⟨X',fun _ h ↦ ⟨(hu h).1,(hu h).2.1⟩,Y',fun _ h ↦ (hw h).1,
    α,β,hα,hβ,h₁,h₂,s,⟨ha.trans_le hs.1,hs.2.trans_lt hb⟩,M,L,hL,n,hn⟩

end Incidence

end PMix.Fixed
