module

public import PMix.SectorInfinite
public import PMix.SectorCrossing
public import PMix.SectorBase

/-! # A chart criterion that forces a mobile orbit -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
variable {X Γ L : Type*} {g : Γ → X → X} {k d : ℕ} [Field L]

theorem Grid.region (B : Grid L g d) (hk : 2 < k) (x : X)
    (E : L × L →+ ℝ × ℝ) (v : Fin k → L × L)
    (hbase : ∀ i, ∃ u w : L,
      B.H.shift (v i).1 (B.V.shift (v i).2 (B.H.shift w (B.V.shift u x))) =
      B.H.shift w (B.V.shift u x))
    (hi : Function.Injective (fun c : Fin k → ℤ ↦ (E (∑ i, c i • v i)).2))
    (read : X → ℝ) {r : ℝ} (hr : 0 < r)
    (h : ∀ u, ‖E u‖ < r → read (B.shift u x) - read x = (E u).2)
    {e : Equiv.Perm X} (he : Acts g e) (hc : Crossing g d (e x)) : HasRegion g x := by
  apply he.at_root B.moves hc
  refine B.infinite hk x E v ?_ hi read hr h
  intro i
  obtain ⟨u,w,hw⟩ := hbase i
  exact B.base u w hw

end PMix.Sectors
