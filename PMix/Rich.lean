module

public import PMix.FiniteWitnesses
public import PMix.ReturnSpread
public import PMix.DualForm
public import PMix.StationaryDrift

/-! # Uniform algebraic hypotheses for every sufficiently inclusive dictionary -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory PMix.Window
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {ι : Type*} {δ : ℝ} {D : ι → Square k}

structure Rich (D : ι → Square k) (δ : ℝ) : Prop where
  even : Even k
  dim : 4 ≤ k
  pos : 0 < δ
  le : δ * k ≤ 1
  adm : ∀ i, Admissible δ (D i)
  sep : Separating D
  pres : ∀ i, Preserves (Reversal.dualForm k) (D i)
  grows : ∀ i j, 2 ≤ total ((D i).row j)
  high : ∀ C : ℝ, ∃ w, C < second (multiply D w)

theorem Rich.positive [Fintype ι] (h : Rich D δ) {L : WalkLaw ι (Flag k δ)}
    (ha : ∀ i, L.move i = advance (h.adm i))
    {μ : Measure (Flag k δ)} [IsProbabilityMeasure μ] (hL : L.push μ = μ) :
    0 < mean L μ D := by
  have : NeZero k := ⟨by have := h.dim; omega⟩
  exact mean_positive hL h.adm ha h.sep (Reversal.dual_skew h.even)
    (Reversal.dual_unit h.even) (Reversal.dual_transverse h.dim h.even)
    h.pos h.le h.pres h.grows h.high

end PMix.Wedge

namespace PMix.Reversal.Marking
open PMix.Wedge PMix.Rauzy

variable {n d : ℕ} (P : Marking n)

theorem rich (hn : 4 ≤ n+1) (hk : Even (n+1)) :
    ∃ δ : ℝ, ∀ d : ℕ, 0 < d → ∃ F : Finset (Chunk P.Letter d),
      ∀ {η : Type} (f : η → Chunk P.Letter d), (∀ i ∈ F, ∃ j, f j = i) →
        Rich (P.grouped d ∘ f) δ := by
  obtain ⟨δ,hδ,hu,ha⟩ := P.spread_exists
  refine ⟨δ,fun d hd ↦ ?_⟩
  obtain ⟨F,hf⟩ := P.finite_witnesses hd hn hk
  refine ⟨F,?_⟩
  intro η f ht
  have h : Carries (P.grouped d) F (P.grouped d ∘ f) := by
    intro i hi
    obtain ⟨j,rfl⟩ := ht i hi
    exact ⟨j,rfl⟩
  have hm (i : η) : Admissible δ ((P.grouped d ∘ f) i) := Admissible.words ha _
  obtain ⟨hs,hg⟩ := hf h hm
  refine ⟨hk,hn,hδ,hu,hm,hs,?_,?_,hg⟩
  · intro i
    exact Preserves.words (A := P.matrix)
      (fun j ↦ dual_preserved hk (segment_walk P.left P.right j.property.1)) (f i).val
  · intro i j
    change 2 ≤ total ((multiply P.matrix (f i).val).row j)
    have hl := (f i).property
    cases he : (f i).val with
    | nil => rw [he,List.length_nil] at hl; omega
    | cons a w =>
      change 2 ≤ total ((P.matrix a * multiply P.matrix w).row j)
      rw [PMix.Wedge.row_mul]
      apply le_trans _ ((Admissible.words ha w).inc ((ha a).nonneg j))
      refine le_trans ?_ (P.row_lower a j)
      exact_mod_cast (show 2 ≤ n+1 by omega)

end PMix.Reversal.Marking
