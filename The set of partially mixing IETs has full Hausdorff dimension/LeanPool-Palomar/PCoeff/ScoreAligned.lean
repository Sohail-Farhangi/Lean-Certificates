module

public import PCoeff.ScoreWings
public import PCoeff.ScoreTune
public import PCoeff.ScoreNormalize

/-! # Charged central patches at every sufficiently small coefficient -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}

open Incidence
namespace Bridge
variable (Z : Shaft S) (W : Wings S K L T n) {ε : ℝ}
  {X Y : Set (Space (p+2))} {μ ν : Measure (Space (p+2))}


structure Aligned (Z : Shaft S) (W : Wings S K L T n) (m : ℕ) (u : ℝ) where
  X : Set (Space (p+2))
  Y : Set (Space (p+2))
  μ : Measure (Space (p+2))
  ν : Measure (Space (p+2))
  [finX : IsFiniteMeasure μ]
  [finY : IsFiniteMeasure ν]
  D : ℝ
  R : ℝ
  M : ℝ
  A : ℝ
  j : ℕ
  scale : Scale D (L/n) R
  left : Cloud μ X D (L/n) R
  right : Cloud ν Y D (L/n) R
  hx : X ⊆ rays (W.points false)
  hy : Y ⊆ rays (W.points true)
  pos : 0 < A
  charge : Charged μ ν X (Z.score (m*u) u) M A j
  exact_of : ∀ x ∈ W.points false, ∀ y ∈ W.points true, ∀ s ∈ Icc (1:ℝ) 2, ∀ t ∈ Icc (1:ℝ) 2,
    s • x ∈ X → Z.score (m*u) u (s • x) (t • y) = 0 → Exact (Z.center m) x y u

attribute [instance] Aligned.finX Aligned.finY

theorem align (hL : 0 < L) (hε : 24*(L/n) ≤ 1) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ m, Nonempty (Aligned Z W m u) := by
  obtain ⟨D,R,h,μ,ν,hm,hn,h₁,h₂⟩ :=
    jointly (rich_left W) (rich_right W) (by positivity) hε
  obtain ⟨V,hV⟩ := Z.ceiling S.cut S.standard S.bent S.swept h₁.compact h₂.compact
    (ray_left W) (ray_right W)
  obtain ⟨z,hz,M,hf⟩ := Z.uniform V
  obtain ⟨δ,hδ,X,hX,he,Y,hY,α,β,ha,hb,ha',hb',s,hs,N,A,hA,j,hj⟩ :=
    Z.focus S.cut S.standard S.bent S.swept h h₁ h₂ (ray_left W) (ray_right W)
      S.unflat hz M hV
  filter_upwards [(rounding hs.1).1.eventually (hf δ hδ),Z.tuned hs hj] with u hu hc
  refine ⟨⌊s/u⌋₊,⟨⟨X,Y,α,β,D,R,N,A,j,h,ha',hb',hX,hY,hA,hc.2,?_⟩⟩⟩
  exact fun x hx y hy r hr t ht h₀ heq ↦
    hu x (points_left W hx) y (points_right W hy) u hc.1
      (Z.normalize_mark hr (he _ h₀)) (Z.normalize_tune hr ht heq)

end Bridge

end Mosaic

end PMix.Fixed
