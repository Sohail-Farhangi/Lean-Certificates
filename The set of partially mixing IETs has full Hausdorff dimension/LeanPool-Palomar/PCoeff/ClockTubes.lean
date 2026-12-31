module

public import PCoeff.ClockCover
public import PCoeff.ClockMass
public import PCoeff.ClockRead
public import PCoeff.ShiftUniform

/-! # Simultaneous same-label returns in one absolute class -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}


def Covers (r : Rows (Fin k)) (x : Fin k → ℝ) (D : Finset (List (Fin k)))
    (w : List (Fin k)) (E : Fin k → Set ℝ) : Prop :=
  (∀ i, E i ⊆ piece r.top x i) ∧ (∀ i, MeasurableSet (E i)) ∧
  ∀ i a, a ∈ E i → ∃ u ∈ D, same r u w ∧ ∃ b ∈ piece r.top x i, follows r x u a b

variable {D : Finset (List (Fin k))} {E : Fin k → Set ℝ}

theorem Covers.mass_le (h : Covers r x D w E) (g : Walk p l r) (hp : p.Valid)
    (hw : Widths l y x) (hy : Normalized y) (ht : ∀ i, x i ≤ t)
    {n N : ℕ} (hc : ∀ u ∈ D, same r u w → ∃ j ∈ range N, time l u = n+j) :
    tick l ⬝ᵥ size E ≤ μ.real (Shift.tube (p.iet y) N n t) := by
  rw [← towers_mass g hp hw hy h.1 h.2.1]
  refine measureReal_mono (Set.iUnion_subset fun i z hz ↦ ?_)
  obtain ⟨m,hm,a,ha,rfl⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨u,hu,he,b,hb,hf⟩ := h.2.2 i a ha
  obtain ⟨j,hj,ht'⟩ := hc u hu he
  exact Set.mem_iUnion₂.mpr ⟨j,hj,ht' ▸ hf.near g hp hw (h.1 i ha) hb (mem_range.mp hm) (ht i)⟩

end Clock

end PMix.Fixed
