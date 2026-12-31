module

public import PCoeff.FabricPartner

/-! # The full grid acts commutatively on triple components -/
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


variable (hs : Edge.Separated B.row (height B.row B.z))
  (hd : Order.Distinct B.row B.b B.w B.d)
include hs hd

theorem stays_all (p : Corner B.radius) (a : B.Points) (h : a ∈ B.fiber p) :
    B.wheel a ∈ B.componentAt a := by
  by_cases h₀ : B.wheel a = a
  · rw [h₀]; exact root_mem _ _
  let t := big B.radius_pos
  have ht : Acts B.action B.wheel := B.mesh.acts t
  have hh : B.wheel a ∈ B.fiber p := B.mesh.maps t p (big_covers _ p) h
  obtain ⟨i,hi,rfl⟩ := h
  by_cases ha : i = B.a
  · obtain ⟨j,hj,he⟩ := hh
    have hn : j ≠ B.a := by
      intro he'
      rw [he',← ha] at he
      exact h₀ he.symm
    have hk : B.wheel (B.wheel (B.hub p i)) ∈ B.componentAt (B.wheel (B.hub p i)) := by
      rw [show B.wheel (B.hub p i) = B.hub p j from he.symm]
      exact B.stays_inside hs hd p hn hj
    have hw := ht.symm.push B.shifts hk
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hw
    exact hw
  exact B.stays_inside hs hd p ha hi

theorem rect_stays (t : PMix.Sectors.Boxes B.radius) (a : B.Points) :
    B.rect t a ∈ B.componentAt a := by
  by_cases he : ∃ p : Corner B.radius, a ∈ B.fiber p ∧ covers t p
  · obtain ⟨p,hp,h⟩ := he
    rw [B.mesh.same _ _ p h (big_covers B.radius_pos p) hp]
    exact B.stays_all hs hd p a hp
  rw [B.rect_rest t a (fun p hp h ↦ he ⟨p,hp,h⟩)]
  exact root_mem _ _

def planeGrid (hs : Edge.Separated B.row (height B.row B.z))
    (hd : Order.Distinct B.row B.b B.w B.d) : Grid B.field B.action 3 :=
  gridOfBoxes B.east B.north B.shifts B.radius_pos fun a b ha ha' hb hb' x ↦
    B.rect_stays hs hd (⟨a,ha,ha'.le⟩,⟨b,hb,hb'.le⟩) x

end Sheet

end Fabric

end PMix.Fixed
