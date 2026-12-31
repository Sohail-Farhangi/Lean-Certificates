module

public import PCoeff.IslandUniform

/-! # Transfer of the uniform history condition to all interior windows -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)

open PMix.Tree PMix.Window.Mixed PMix.Wedge PMix.Lineage Matrix Real
open scoped Matrix
variable {k : ℕ} {A : β → Square k} {h : Row k} {δ a η t : ℝ}
    {ω : ℕ → β} {D : Settings A} {H : ℕ → Row k}


theorem interior (g : Growth A δ) (hd : Direction δ h)
    (hω : ∀ r i, On Q P i r → ω r = Y ((r:ℤ)-mid Q P i))
    (hu : Uniform (A ∘ Y)) {ζ : ℝ} (hz : 0 < ζ) (D : Settings A) :
    ∃ a η : ℝ, 0 < a ∧ 0 < η ∧ InRun Q P (height A h ω) D.B ζ a η := by
  obtain ⟨a,η,ha,he,hr⟩ := hu D.B ζ D.two hz
  refine ⟨a,η,ha,he,?_⟩
  filter_upwards [hr] with m hm i j hl hj
  have hh : Direction δ (height A h ω (P i)) := hd.image (Admissible.words g.adm _)
  apply hm j (-(Q i:ℤ)) _ _ hj hh.nonneg hh.pos
  intro r hr
  rw [height_next,hω _ i (by unfold On; omega),Function.comp_apply,
    show ((P i+r:ℕ):ℤ)-mid Q P i = -(Q i:ℤ) + r by unfold mid; omega]

end Islands

end PMix.Fixed
