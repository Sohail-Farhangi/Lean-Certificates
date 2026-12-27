module
public import Revision.RFirst
public import Revision.ULemma

/-! The two cases of Lemma 16.2 with the compact step presented by an arbitrary (possibly nonergodic) group cover. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



open Reduction
def SkewStep (Z Y : Process) : Prop :=
  ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K) (_ : Group K)
    (_ : IsTopologicalGroup K) (_ : MeasurableSpace K) (_ : BorelSpace K)
    (ν : Measure K) (_ : IsProbabilityMeasure ν) (_ : ν.IsMulLeftInvariant)
    (_ : ν.IsOpenPosMeasure), ∃ a : Raw Z K, Nonempty (RawCover a ν Y)

variable {Z Y : Process} {G D : Type} [Group G] [TopologicalSpace G] [Group D]
    {T J : G} {φ : D →* G}

theorem SkewStep.first (s : SkewStep Z Y) (hz : Subsingleton Z.Y)
    (h : Place T J) : Good T Y J := by
  obtain ⟨K,_,_,_,_,_,_,ν,_,_,_,a,⟨p⟩⟩ := s
  exact p.first hz h

theorem SkewStep.good [ContinuousMul G] (s : SkewStep Z Y) (hz : Z.Ergodic)
    (hg : ∀ d, Good T Z (φ d)) (h : Selects φ J) : Good T Y J := by
  obtain ⟨K,_,_,_,_,_,_,ν,_,_,_,a,⟨p⟩⟩ := s
  exact general_lifting hz hg h p

theorem skew16_2_graph [ContinuousMul G] (s : SkewStep Z Y) (hz : Z.Ergodic)
    (hg : ∀ d, Good T Z (φ d)) (h : Pairs φ J) : Good T Y J :=
  s.good hz hg h.selects

theorem skew16_2_cyclic [IsTopologicalGroup G] (s : SkewStep Z Y) (hz : Z.Ergodic)
    (hg : ∀ a : ℤ, Good T Z (T^a)) (h : Cyclic T) (a : ℤ) : Good T Y (T^a) := by
  have he : powers T (Multiplicative.ofAdd 1) = T := zpow_one T
  have hh : Cyclic (powers T (Multiplicative.ofAdd 1)) := he.symm ▸ h
  have hi : Selects (powers T) (powers T (Multiplicative.ofAdd 1) ^ a) :=
    Cyclic.selects (powers T) hh a
  rw [he] at hi
  exact s.good (φ:=powers T) hz (fun d => hg d.toAdd) hi

end Katznelson.Lifting
end
