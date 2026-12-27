module
public import Revision.XQCanopy
public import Revision.XQArchive

/-! Tighten precisely the base targets to enforce all of the previous visits. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

variable {X : Type} [MetricSpace X] {T : System X} {V : Pol → Set X} {W Z : Set X}
    {F P : Finset Pol} {d : ℕ} {x y : X} {L : Finset ℤ} {B : Logbook} {l i n : ℤ}

def zoom (T : System X) (V : Pol → Set X) (A : Set X) (i : ℤ) (p : Pol) :=
  T i ⁻¹' V p ∩ {w | V p = V 0 → w ∈ A}

theorem zoom_eq {A : Set X} {p : Pol} (he : V p = V 0) :
    zoom T V A i p = zoom T V A i 0 := by simp [zoom,he]

theorem zoom_open {A : Set X} (ha : IsOpen A) {p : Pol} (hp : IsOpen (V p)) :
    IsOpen (zoom T V A i p) := by
  by_cases h : V p = V 0
  · rw [zoom_eq h]
    simpa [zoom] using (((h ▸ hp : IsOpen (V 0)).preimage (T.cont i)).inter ha)
  simpa [zoom,h] using hp.preimage (T.cont i)

variable [CompactSpace X] [Fact (Distal T)]

theorem zoom_ready (hr : Ready T F d V W x) (hc : Canopy T F V W L Z)
    (hy : saved T F P V L Z l B y) (hi : i ∈ L) (he : T i y ∈ V 0) :
    Ready T F d (zoom T V (archive T F B V) i) (band T P B Z) y := by
  have hb := band_open hc.reg P B
  have ha := archive_open hr B
  refine ⟨zoom_open ha hr.base,fun p hp => zoom_open ha (hr.opens p hp),
    ⟨he,fun _ => hy.2.1⟩,?_,hb.op,hb.full,hy.2.2,fun p hp e => zoom_eq (hr.low _ hp e)⟩
  intro p hp
  by_cases h : V p = V 0
  · rw [zoom_eq h]
    exact near_self ⟨he,fun _ => hy.2.1⟩
  simpa [zoom,h] using near_time i (hc.reach i hi y hy.2.2.1 p hp)


end Katznelson.Progression
end
