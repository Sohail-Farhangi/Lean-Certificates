module

public import PCoeff.StampNext
public import PCoeff.TraversePair

/-! # First-return injectivity on a shortened suspension section -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Stamp

open Prism.Hinge.Strand Prism.Hinge.Thread
variable {l : List (Arrow (Fin k))} {p₁ : Rows (Fin k)}


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem shorten (Z : Floor W p x (product ℝ l *ᵥ z) d P)
    (h : Walk p l r₀) (hw : Widths l x a₀) (hd : ∀ j, d ≤ a₀ j)
    (hK : 0 < K) (hh : ∀ i, K ≤ height p (product ℝ l *ᵥ z) i) :
    Floor W r₀ a₀ z d P := by
  have hp := Z.valid
  have hr := h.valid hp
  have hx := (h.width_iff.mp hw).1
  refine ⟨Fabric.chart_walk Z.toChart h hp hw hd,hr,hx,Z.up,?_⟩
  intro i j a b t ha hb ht he
  have ha' := piece_subset_base hr.1 (fun m ↦ (hr.2.2 m).1) hx _ ha
  have hb' := piece_subset_base hr.1 (fun m ↦ (hr.2.2 m).1) hx _ hb
  have hu : base a₀ ⊆ base x := fun _ hm ↦
    ⟨hm.1,hm.2.trans_le (Finset.sum_le_sum fun m _ ↦ Edge.width_mono hw m)⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (t/K)
  obtain ⟨U,hU,hc⟩ := Z.passages (hu ha') (hu hb') hh ht.1 ((div_lt_iff₀ hK).mp hn) he
  by_cases hs : U = []
  · subst U
    exact ⟨hU,by simpa [cost,dotProduct,vector,visits] using hc.symm⟩
  obtain ⟨o,V,ho,rfl,_⟩ := peel h hp hw ha' hb' hU hs
  obtain rfl := piece_unique hx ha ho (hr.2.2 i).1 (hr.2.2 o).1
  rw [cost_add,Traverse.cost_label h hp,cancel' h] at hc
  exact False.elim (ht.2.not_ge ((le_add_of_nonneg_right (cost_nn Z.high V)).trans hc.le))

end Stamp

end Defect

end PMix.Fixed
