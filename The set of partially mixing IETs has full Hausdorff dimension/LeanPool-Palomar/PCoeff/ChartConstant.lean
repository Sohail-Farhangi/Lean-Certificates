module

public import PCoeff.ChartMinimum

/-! # The common constant and its independence of the return sections -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
open Peak Return Hinge.Strand PMix.Lineage
open scoped Classical
variable {k n : ℕ} {π : Equiv.Perm (Fin k)}

theorem leading_unique {c c' : ℝ} (h : Expansion k (P k false) c)
    (h' : Expansion k (P k false) c') : c = c' :=
  tendsto_nhds_unique h h'

/-- One real constant works for every choice of symmetric sections in the
finite prescription. In particular the displayed minima are attained and
independent of those choices. -/
theorem explicitConstant (hk : 4 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      (∀ g, Expansion k (P k g) c ∧ Expansion k (D k g) c) ∧
      (∃ T : Shining (Fin.revPerm (n := k)), Solitary T.row ∧ Peak.Symmetric T) ∧
      (∃ G : ∀ i : Peak.Index k, Shining i.val, ∀ i, Peak.Symmetric (G i)) ∧
      ∀ T : Shining (Fin.revPerm (n := k)), Solitary T.row → Peak.Symmetric T →
        ∀ G : ∀ i : Peak.Index k, Shining i.val, (∀ i, Peak.Symmetric (G i)) →
          (candidates T G).Finite ∧ IsLeast (candidates T G) c := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
  obtain ⟨c,hc,he⟩ := theoremC (n+2) hk
  choose G hg using fun i : Peak.Index (n+2) ↦ symmetric_exists hk i.property
  refine ⟨c,hc,he,twin_reverse hk,⟨G,hg⟩,?_⟩
  intro T hs ht S hS
  obtain ⟨d,hd,_,he'⟩ := minimum_cost hk T hs ht S hS
  exact ⟨finite_candidates T S,leading_unique (he' false).1 (he false).1 ▸ hd⟩

end Prism
end PMix.Fixed
