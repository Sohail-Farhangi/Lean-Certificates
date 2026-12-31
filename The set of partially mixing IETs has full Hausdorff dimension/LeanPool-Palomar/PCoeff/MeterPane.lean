module

public import PCoeff.MeterCommon
public import PCoeff.DefectCell

/-! # Coordinates and measurability of the sampled column -/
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

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Meter
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}


def inside (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (l : Fin k) (G : Set ℝ) : Set X :=
  {q | ∃ a ∈ G, ∃ b ∈ Ico 0 (height p z l), q = P (L p x l+a) b}

theorem coords (Z : Floor W p x z d P)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (hy : y ∈ Ico 0 (height p z i)) (hb : b ∈ Ico 0 (height p z j))
    (he : P (L p x i+u) y = P (L p x j+v) b) :
    i = j ∧ u = v ∧ y = b := by
  have h₁ : Here p z i (y-L p z i) := by rw [Here,add_sub_cancel,← height_roof]; exact hy
  have h₂ : Here p z j (b-L p z j) := by rw [Here,add_sub_cancel,← height_roof]; exact hb
  obtain ⟨h₃,h₄,h₅⟩ := Riding.unique Z hu hv h₁ h₂ (by simpa only [cell,add_sub_cancel] using he)
  subst j
  exact ⟨rfl,h₄,by linarith only [h₅]⟩

theorem inside_meas [StandardBorelSpace X] (Z : Floor W p x z d P)
    (hm : Measurable (Function.uncurry P)) (hG : MeasurableSet G) (hg : G ⊆ Ico 0 (x l)) :
    MeasurableSet (inside P p x z l G) := by
  let S : Set (ℝ × ℝ) := G ×ˢ Ico 0 (height p z l)
  have hS : MeasurableSet S := hG.prod measurableSet_Ico
  let F : S → X := fun a ↦ P (L p x l+a.val.1) a.val.2
  have hF : Measurable F :=
    hm.comp ((measurable_const.add (measurable_fst.comp measurable_subtype_coe)).prodMk
      (measurable_snd.comp measurable_subtype_coe))
  have hI : Function.Injective F := by
    intro a b h
    have ha := coords Z (hg a.property.1) (hg b.property.1) a.property.2 b.property.2 h
    exact Subtype.ext (Prod.ext ha.2.1 ha.2.2)
  have hr : inside P p x z l G = Set.range F := by
    ext a
    constructor
    · rintro ⟨u,hu,b,hb,rfl⟩
      exact ⟨⟨(u,b),hu,hb⟩,rfl⟩
    rintro ⟨w,rfl⟩
    exact ⟨_,w.property.1,_,w.property.2,rfl⟩
  rw [hr]
  have := hS.standardBorel
  exact (hF.measurableEmbedding hI).measurableSet_range

end Meter
end Riding
end Defect
end PMix.Fixed
