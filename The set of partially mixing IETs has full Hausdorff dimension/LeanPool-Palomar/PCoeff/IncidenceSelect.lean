module

public import PCoeff.IncidenceLarge

/-! # Persistence of positive mass in a neighborhood of a level -/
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


variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem persist (h : Scale D ε R) (hx : Cloud μ X D ε R) (hy : Cloud ν Y D ε R)
    (P G H : Kernel k) (s : ℝ)
    (hp : ∀ᶠ z : ℝ × ℝ in 𝓝 (s,0), Active (pencil P G H z.1 z.2) X M)
    (he : tailCost k D R M * shrink^n < L)
    (hf : 2*L < mass μ ν (pencil P G H s 0) (width n)) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (s,0), Active (pencil P G H z.1 z.2) X M ∧
      ∀ m ≥ n, L < mass μ ν (pencil P G H z.1 z.2) (width m) := by
  have hc := (mass_cont μ ν (width_pos n)).comp (pencil_cont P G H)
  have hh := hc.continuousAt (x := (s,0)) (lt_mem_nhds hf)
  filter_upwards [hp,hh] with z hz h₁
  refine ⟨hz,fun m hm ↦ ?_⟩
  change 2*L < mass μ ν (pencil P G H z.1 z.2) (width n) at h₁
  linarith only [h₁,he,(abs_le.mp (h.tail hx hy hz hm)).2]

theorem select_level (h : Scale D ε R) (hx : Cloud μ X D ε R) (hy : Cloud ν Y D ε R)
    (H : Kernel k) (hC : 0 < C) (hδ : 0 < δ)
    (hp : interiorBand P G X Y a b δ C)
    (ha : ∀ s ∈ Icc a b, ∀ᶠ z : ℝ × ℝ in 𝓝 (s,0), Active (pencil P G H z.1 z.2) X M)
    (hm : 0 < (μ.prod ν).real univ) :
    ∃ s ∈ Icc a b, ∃ L : ℝ, 0 < L ∧ ∃ n : ℕ,
      ∀ᶠ z : ℝ × ℝ in 𝓝 (s,0), Active (pencil P G H z.1 z.2) X M ∧
      ∀ m ≥ n, L < mass μ ν (pencil P G H z.1 z.2) (width m) := by
  have h₁ : Tendsto (fun L : ℝ ↦ volume.real (Icc a b) * (2*L)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.const_mul 2).const_mul (volume.real (Icc a b))
  obtain ⟨L,hL,hL'⟩ := ((h₁.eventually (eventually_lt_nhds
    (mul_pos hm (show 0 < 1/(2*C) by positivity)))).and self_mem_nhdsWithin).exists
  have h₂ : Tendsto (fun n ↦ width n / (2*C)) atTop (𝓝 0) := by
    simpa using width_zero.div_const (2*C)
  obtain ⟨n,he,hf⟩ := ((h₂.eventually (eventually_lt_nhds hδ)).and
    ((tail_zero (tailCost k D R M)).eventually (eventually_lt_nhds
      (show 0 < L from hL')))).exists
  obtain ⟨s,hs,hg⟩ := large_sample H hx hy hC (width_pos n) he.le hp hL
  exact ⟨s,hs,L,hL',n,persist h hx hy P G H s (ha s hs) hf hg⟩

end Incidence

end PMix.Fixed
