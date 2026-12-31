module

public import PCoeff.CoilGrid
public import PCoeff.CoilBasis
public import PCoeff.CoilUndo

/-! # The quadratic rank condition pulls back under elementary arrows -/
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

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}

open PMix.Fixed.RankBand.Relay.Loft.Reflected
variable {v : Fin k → ℝ}

open PMix.Fixed.RankBand.Relay PMix.Window

open PMix.Fixed.RankBand RankBand.Relay.Loft PMix.Fixed.Absolute.Frame
variable {E : Arrow (Fin k)} {H I : Matrix (Fin k) (Fin k) ℝ}


theorem carrying (hp : p.Valid) (he : Step p E q) (hb : Split q I) (hg : Grid v) :
    Carried E (upper p) I v :=
  grid_induct (Carried.zero ..) (Carried.unit hp he hb)
    (fun _ _ h h' ↦ h.add h' hp he (upper_split hp) hb) (fun _ h ↦ h.neg) hg

theorem matched_before (hp : p.Valid) (he : Step p E q) (h : Matched q) :
    Matched p := by
  have h₀ v : E.matrix ℝ *ᵥ undo [E] v = v := by
    simpa [product] using cancel (.cons he (.nil q)) v
  have hk v (hv : Suspend.height p v = 0) :
      Suspend.height p (E.matrix ℝ *ᵥ undo [E] v) = 0 := by rw [h₀,hv]
  have ht v (hv : Suspend.height p v = 0) (i : Fin k) :
      position p.top v i = position q.top (undo [E] v) i := by
    have h₁ := keep he hp (hk v hv) (kernel_after hp he (hk v hv)) i
    rwa [h₀] at h₁
  obtain ⟨o,hq,I,hi,ho⟩ := h
  refine ⟨o,?_,upper p,upper_split hp,?_⟩
  · intro v hv i
    rw [ht v hv i,ht v hv o]
    exact hq _ (kernel_after hp he (hk v hv)) i
  intro v hg hv hu t ht' he'
  have hm : Grid (undo [E] v) := ungrid he (by rwa [h₀])
  obtain ⟨_,_,s,hs,ha⟩ := carrying hp he hi hm
  rw [h₀] at ha
  apply ho _ hm (kernel_after hp he (hk v hv)) (by rwa [← ht v hv]) (t-s) (ht'.sub hs)
  linarith only [he',ha]

end Coil
end Hinge
end Prism
end PMix.Fixed
