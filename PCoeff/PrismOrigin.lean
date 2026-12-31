module

public import PCoeff.PrismSimple

/-! # Choosing a genuine absolute clock by relabelling -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}


theorem clean_from (hp : p.Valid) (ha : Absolute p) (hs : Simple p)
    (hw : Walk p l r) (he : Reach r p) :
    ∃ O : Origin r, O.CleanOrder true := by
  obtain ⟨σ,hσ⟩ := enumerate hp.1 fun i ↦ (hp.2.2 i).1
  obtain ⟨τ,hτ⟩ := enumerate hp.2.1 fun i ↦ (hp.2.2 i).2
  let π := σ.trans τ.symm
  have hb : p.bottom = (initial π).bottom.map σ := by
    rw [← hτ,initial,List.map_map]
    congr 1
    funext i
    simp [π]
  have hl (y) := (iet_label σ hσ.symm hb y).trans (initial_iet π _)
  exact ⟨⟨p,l,σ,π,hp,ha,hw,he,hl⟩,fun _ _ _ h ↦ no_pair hs hσ hτ h⟩

def Solitary (r : Rows (Fin k)) := ∀ p, Reach r p → Simple p

theorem clean (hr : Standard r) (hs : Solitary r) :
    ∃ O : Origin r, O.CleanOrder true := by
  obtain ⟨p,hp,ha,he,⟨l,hw⟩,_⟩ := get_absolute hr
  exact clean_from hp ha (hs p he) hw he

end Prism
end PMix.Fixed
