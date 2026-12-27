module
public import Revision.RTheoremC
public import Revision.FRank

/-! An inverse sequence separating disjoint compact sets generates the measure algebra. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : System X} {μ : ProbabilityMeasure X}
    {Y : ℕ → Type} [∀ i, TopologicalSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)] [∀ i, T2Space (Y i)]
    {S : ∀ i, System (Y i)} (π : ∀ i, Factor T (S i))

theorem approximation (h : T.ErgodicLaw μ)
    (sep : ∀ K L : Set X, IsCompact K → IsCompact L → Disjoint K L →
      ∃ i, ∀ x ∈ K, ∀ y ∈ L, (π i).f x ≠ (π i).f y) :
    Levels.Approx (measured h.1)
      (fun W => ∃ i, measured ((π i).ergodic h).1 = W) := by
  intro A ha ε hε
  change Set X at A
  obtain ⟨K,hk,hK,hk'⟩ := ha.exists_isCompact_sdiff_lt (measure_ne_top (μ:Measure X) A) hε.ne'
  obtain ⟨L,hl,hL,hl'⟩ := ha.compl.exists_isCompact_sdiff_lt
    (measure_ne_top (μ:Measure X) Aᶜ) hε.ne'
  obtain ⟨i,hi⟩ := sep K L hK hL (Set.disjoint_left.mpr fun x hx hy => hl hy (hk hx))
  let F : Levels.Factor (measured h.1) (measured ((π i).ergodic h).1) :=
    ⟨(π i).f,⟨(π i).cont.measurable,rfl⟩,fun j => ae_of_all _ ((π i).intertwine j)⟩
  refine ⟨_,⟨i,rfl⟩,F,(π i).f '' K,(hK.image (π i).cont).isClosed.measurableSet,
    lt_of_le_of_lt (measure_mono ?_) hl',lt_of_le_of_lt (measure_mono ?_) hk'⟩
  · rintro y ⟨⟨x,hx,hxy⟩,hy⟩
    exact ⟨hy,fun hh => hi _ hx _ hh hxy⟩
  rintro x ⟨hx,hx'⟩
  exact ⟨hx,fun hy => hx' ⟨x,hy,rfl⟩⟩

end Katznelson.Lifting
end
