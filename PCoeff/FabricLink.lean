module

public import PCoeff.FabricDrive
public import PCoeff.DefectLaneUnique
public import PCoeff.TriadDouble

/-! # Linking the endpoints of each active lane by triples -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)

open PMix.Sectors.Motion Defect
variable {s v : ℝ}


abbrev hub (p : Corner B.radius) (i : Fin k) := B.knot i p.1.val p.2.val
abbrev componentAt := cluster (patches B.action 3)
abbrev mobileAt (p : Corner B.radius) (i : Fin k) := B.wheel (B.hub p i) ≠ B.hub p i
abbrev stays (p : Corner B.radius) (i : Fin k) :=
  B.wheel (B.hub p i) ∈ B.componentAt (B.hub p i)

theorem linked (p : Corner B.radius) (D : Lane B.m B.w B.z B.d B.g i j)
    (hi : i ≠ B.b) (hj : j ≠ B.b) (ha : B.mobileAt p i) (hb : B.mobileAt p j) :
    B.stays p i ∧ B.stays p j := by
  obtain ⟨f,hf,he,ho⟩ := B.isolate p
  have h₁ : f (B.hub p i) = B.wheel (B.hub p i) := he ⟨i,hi,rfl⟩
  have h₂ : f (B.hub p j) = B.wheel (B.hub p j) := he ⟨j,hj,rfl⟩
  unfold stays
  rw [← h₁,← h₂]
  apply Triad.double_link B.shifts (B.drive_act i j) hf (B.drive_on D hi p)
  · rw [h₁]; exact ha
  · rw [h₂]; exact hb
  intro a hₐ hₜ
  have h₀ (q) (h : f q ≠ q) : q ∈ B.fiber p := by_contra fun hn ↦ h (ho q hn)
  obtain ⟨l,hl,rfl⟩ := h₀ a hₐ
  rw [he (h₀ _ hₜ)] at hₜ
  have hh : l = i := B.room.lane_unique B.floor D hl
    ⟨B.room.pos,le_rfl⟩ p.1.property p.2.property ((B.turn_ne _ _ _).mp hₜ)
  subst l
  rfl

end Sheet

end Fabric

end PMix.Fixed
