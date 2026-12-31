module

public import PCoeff.ScoreCont
public import PCoeff.ScoreTime
public import PCoeff.ClockTransfer

/-! # The area of all strips in one absolute class -/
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

namespace Score
variable {D : Finset (List (Fin k))}


def Fits (r : Rows (Fin k)) (D : Finset (List (Fin k))) :=
  ∃ w ∈ D, w ≠ [] ∧ ∀ u ∈ D, same r u w

def parts (r : Rows (Fin k)) (D : Finset (List (Fin k))) (x : Fin k → ℝ) (i : Fin k) :=
  ⋃ w ∈ D, strip r i w x

def lengths (r : Rows (Fin k)) (D : Finset (List (Fin k))) (x : Fin k → ℝ) (i : Fin k) :=
  ∑ w ∈ D, mass r i w x

theorem union_size (hr : Standard r) (hx : ∀ j, 0 < x j)
    (h : Fits r D) : size (parts r D x) = lengths r D x := by
  obtain ⟨p,hp,ha,_,⟨l,hl⟩,_⟩ := get_absolute hr
  obtain ⟨w,_,_,hw⟩ := h
  funext i
  have hm : ∀ u ∈ D, MeasurableSet (strip r i u x) := fun _ _ ↦ measurableSet_Ico
  rw [size,parts,measureReal_biUnion_finset _ hm (fun w _ ↦ by simp [strip]),lengths]
  · exact sum_congr rfl fun u _ ↦ strip_mass r i u x
  intro u hu v hv hne
  apply Set.disjoint_left.mpr
  intro t ht ht'
  obtain ⟨_,_,_,h₁⟩ := (mem_strip hr.1 hx).mp ht
  obtain ⟨_,_,_,h₂⟩ := (mem_strip hr.1 hx).mp ht'
  exact hne (follows_same_time hr.1 hx h₁ h₂ (ha.exact_time hl hp (same_pair (hw u hu) (hw v hv))))

end Score

end Clock

end PMix.Fixed
