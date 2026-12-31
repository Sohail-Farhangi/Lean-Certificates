module

public import PCoeff.DefectUnique
public import PCoeff.DefectPulse
public import PCoeff.DefectSpread

/-! # All marked points have a common small base chart -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

variable (h : Room m x z d g) (Z : Floor W p x z d P)

omit [MeasurableEq X] [IsFiniteMeasure μ]
namespace Room
include h Z

variable (D : Apart m x d)
include D


theorem contained (hf : Full p x z P) (he : e ∈ Ioc 0 d) (q : X)
    (hq : q ∈ pulse W m x z g e) :
    ∃ u ∈ Ico 0 e, ∃ v ∈ Ico 0 e, q = P (L p x m.l+u) v := by
  obtain ⟨i,u,hu,y,hy,hq'⟩ := hf (W.V.move (L p z m.l) q)
  rw [pulse,mem_preimage,hq'] at hq
  obtain ⟨hi,hu',hy'⟩ := h.locate Z he hu hy hq.1
  let v := y-L p z i
  have hv : v ∈ Ico 0 e := ⟨sub_nonneg.mpr hy'.1,by unfold v; linarith only [hy'.2]⟩
  have hh : y = L p z i+v := by unfold v; ring
  have hp := hq.2
  rw [hh] at hp
  have heq := h.identifies Z D hi he ⟨hu.1,hu'⟩ hv hp
  subst i
  refine ⟨u,⟨hu.1,hu'⟩,v,hv,(W.V.move (L p z m.l)).injective ?_⟩
  rw [hq',Z.up,add_comm v,hh]

theorem anchor (hf : Full p x z P) (he : e ∈ Ioc 0 d) :
    Anchor x P d e (pulse W m x z g e) := by
  intro q hq q' hq'
  obtain ⟨a,ha,b,hb,rfl⟩ := h.contained Z D hf he _ hq
  obtain ⟨a',ha',b',hb',rfl⟩ := h.contained Z D hf he _ hq'
  have hx (u : ℝ) (hu : u ∈ Ico 0 e) : L p x m.l+u ∈ base x :=
    piece_subset_base Z.valid.1 (fun j ↦ (Z.valid.2.2 j).1) Z.widths m.l
      ⟨le_add_of_nonneg_right hu.1,add_lt_add_right (hu.2.trans_le (he.2.trans (h.wide _))) _⟩
  refine ⟨_,_,a'-a,b'-b,hx a ha,?_,⟨hb.1,hb.2.trans_le he.2⟩,?_,rfl,?_,?_,?_⟩
  · rw [show L p x m.l+a+(a'-a) = L p x m.l+a' by ring]
    exact hx a' ha'
  · rw [show b+(b'-b) = b' by ring]
    exact ⟨hb'.1,hb'.2.trans_le he.2⟩
  · congr 1 <;> ring
  · exact abs_le.mpr (by constructor <;> linarith only [ha.1,ha.2,ha'.1,ha'.2])
  exact abs_le.mpr (by constructor <;> linarith only [hb.1,hb.2,hb'.1,hb'.2])

end Room

end Defect

end PMix.Fixed
