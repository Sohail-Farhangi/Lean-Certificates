module

public import PCoeff.ShiningLead

/-! # A finite-channel volume test for the common asymptotic -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open Peak Pressure PMix.Lineage
open scoped Classical
variable {n k : ℕ}

namespace Asymptotic
open Return PMix.Fixed.Clock
variable {π : Equiv.Perm (Fin (n+2))} (S : Shining π)


def Main :=
  (∃ κ, Hits S κ) ∧ ∃ O : Origin S.row, O.CleanOrder true

variable (hk : 4 ≤ n+2)

structure VolumeTest : Prop where
  some : ∃ i, Main (bright hk i)
  cases : ∀ i, Main (bright hk i) ∨ Excess (bright hk i)

theorem from_volumes (V : VolumeTest hk) :
    ∃ c : ℝ, 0 < c ∧ ∀ g, Expansion (n+2) (P (n+2) g) c ∧
      Expansion (n+2) (D (n+2) g) c := by
  let G (i) := Main (bright hk i)
  let F := Finset.univ.filter G
  have hm (i) : i ∈ F ↔ G i := by simp [F]
  have he : F.Nonempty := by
    obtain ⟨i,hi⟩ := V.some
    exact ⟨i,(hm i).mpr hi⟩
  have hp (i) (hi : i ∈ F) := ((hm i).mp hi).1
  choose! κ hκ using hp
  have hs (i) (hi : i ∈ F) := lead_signs _ hk (hκ i hi)
  let L : Leading (lighted hk) :=
    ⟨F,he,fun i ↦ coefficient (bright hk i) (κ i),
      fun i hi ↦ (hs i hi).1,fun i hi ↦ (hs i hi).2.1,fun i hi ↦ (hs i hi).2.2,
      fun i hi ↦ excess_signs _ hk ((V.cases i).resolve_left (mt (hm i).mpr hi))⟩
  exact asymptotic_lit hk L (fun i hi ↦
    ⟨Mosaic.reach_shining _,((hm i).mp hi).2⟩)

theorem theoremC_of_volumes (h : ∀ (m : ℕ) (hm : 4 ≤ m+2), VolumeTest hm) :
    TheoremC := by
  intro k h4
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  exact from_volumes h4 (h m h4)

end Asymptotic
end PMix.Fixed
