module

public import PCoeff.ShoalEntry
public import PCoeff.SeaMargins

/-! # A cluster of low posts obstructs the upper route -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Shoal
variable {W : List (Fin k)} {c₀ : ℝ}


theorem threshold (hp : p.Valid) (h : Path (After p.top) i U j)
    (he : Path (After p.top) j (j::W) o) (hv : Path (After p.top) o V l)
    (hw : W ≠ []) (hn : ∀ n ∈ W, ¬ After p.bottom j n)
    (hi : b ≤ height p z i) (hl : b ≤ height p z l)
    (hU : ∀ m ∈ U, b ≤ post p z m) (hV : ∀ m ∈ V, b ≤ post p z m)
    (hc : ∀ m ∈ U++(j::W)++V, c₀ ≤ post p z m)
    (hj : 0 ≤ post p z j) (hj' : post p z j ≤ b) :
    min c₀ (b - post p z j) ≤ split p z i l (U++(j::W)++V) := by
  have hh := (h.join he).join hv
  have ht (a) (ha : 0 ≤ a) (hb : a < b) := coincidence hh ha (hb.trans_le hi) (hb.trans_le hl)
  apply min_le_min
  · have hm : c₀ - 0 ≤ volume.real (openLine p z i l (U++(j::W)++V)) := by
      refine base_estimate (p:=p) (z:=z) (i:=i) (j:=l) (U:=U++(j::W)++V) (fun _ h ↦ h.1) ?_
      rintro a ⟨ha,hb⟩
      exact ⟨ht a ha (hb.trans_le ((hc j (by simp)).trans hj')),
        clear hh (fun m hm ↦ hb.trans_le (hc m hm))⟩
    rwa [sub_zero] at hm
  refine base_estimate (p:=p) (z:=z) (i:=i) (j:=l) (U:=U++(j::W)++V) (fun _ h ↦ h.1) ?_
  rintro a ⟨ha,hb⟩
  exact ⟨ht a (hj.trans ha) hb,shut hp h he hv hw hn
    (fun m hm ↦ hb.trans_le (hU m hm)) (fun m hm ↦ hb.trans_le (hV m hm)) ha⟩

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
