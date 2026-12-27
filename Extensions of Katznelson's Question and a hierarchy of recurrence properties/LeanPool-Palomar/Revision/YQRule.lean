module
public import Revision.YQPort

/-! A saturated algebra contains the pullbacks of every finite tuple transforming over it. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Acts (B μ)} {A : Base (B.state μ)} {Y Z : Process}
theorem Saturated.observes (ha : Saturated A H) (p : Port H Y)
    {ι : Type} [Fintype ι] (u : ι → B Y.μ) (m : ℤ → ι → ι → B Y.μ)
    (hm : ∀ n i j, B.pull p.mp (m n i j) ∈ A.S)
    (hf : ∀ n i, B.pull (Y.mp n) (u i) = ∑ j, m n i j * u j)
    (hb : ∀ n i, u i = ∑ j, m n j i * B.pull (Y.mp n) (u j))
    (i : ι) : B.pull p.mp (u i) ∈ A.S := by
  classical
  let n (g) := if h : g ∈ H then (p.moves g h).choose else (0 : ℤ)
  have hn (g) (h : g ∈ H) (x) : g (B.pull p.mp x) = B.pull p.mp (B.pull (Y.mp (n g)) x) := by
    rw [show n g = (p.moves g h).choose by exact dite_eq_left h]
    exact (p.moves g h).choose_spec x
  let L : Rule A H ι :=
    ⟨fun g => Matrix.of (fun i j => B.pull p.mp (m (n g) i j)),fun _ _ i j => hm _ i j⟩
  let v (j) := B.pull p.mp (u j)
  have hs : v ∈ L.sol := by
    intro g hg
    constructor
    · funext l
      change g (B.pull p.mp (u l)) = ∑ j, B.pull p.mp (m (n g) l j) * v j
      rw [hn g hg,hf,map_sum]
      exact sum_congr rfl fun j _ => map_mul _ _ _
    funext l
    change B.pull p.mp (u l) = ∑ j, B.pull p.mp (m (n g) j l) * g (B.pull p.mp (u j))
    exact (congrArg (B.pull p.mp) (hb (n g) l)).trans (by simp only [map_sum,map_mul,hn g hg])
  obtain ⟨U,hu⟩ := Tile.of_rule ha.erg ha.stable hs
  exact ha.capture _ ⟨U,by rw [hu]; exact A.in_block v i⟩

end Katznelson.Lifting.Fibres
end
