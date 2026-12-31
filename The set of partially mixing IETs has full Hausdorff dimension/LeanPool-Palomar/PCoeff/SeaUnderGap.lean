module

public import PCoeff.SeaUnderLevel
public import PCoeff.SeaUnderIsolated

/-! # Size of the lower interval near a unique shallow bottom corner -/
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

namespace Under

theorem gap (hp : p.Valid) (hs : Solitary p)
    (h : Path (After p.bottom) i U j) (he : After p.bottom j o)
    (hv : Path (After p.bottom) o V l)
    (hi : b ≤ height p z i) (hl : b ≤ height p z l)
    (hU : ∀ m ∈ U, b ≤ post p z m) (hV : ∀ m ∈ V, b ≤ post p z m)
    (hj : 0 ≤ post p z j) (hj' : post p z j ≤ b) :
    min (post p z j) (b - post p z j) ≤ split p z i l (U++j::V) := by
  have hh : Path (After p.bottom) i (U++j::V) l := h.join (.step he hv)
  have ht (a) (ha : 0 < a) (hb : a < b) := coincidence hh ha (hb.le.trans hi) (hb.le.trans hl)
  apply min_le_min
  · have hm : post p z j - 0 ≤ volume.real (openLine p z i l (U++j::V)) := by
      refine base_estimate (p:=p) (z:=z) (i:=i) (j:=l) (U:=U++j::V) (fun _ h ↦ h.1) ?_
      rintro a ⟨ha,hb⟩
      have hc := hb.trans_le hj'
      refine ⟨ht a ha hc,clear hh ?_⟩
      intro m hm
      rcases List.mem_append.mp hm with hm|hm
      · exact hc.trans_le (hU m hm)
      rcases List.mem_cons.mp hm with rfl|hm
      · exact hb
      exact hc.trans_le (hV m hm)
    rwa [sub_zero] at hm
  refine base_estimate (p:=p) (z:=z) (i:=i) (j:=l) (U:=U++j::V) (fun _ h ↦ h.1) ?_
  rintro a ⟨ha,hb⟩
  exact ⟨ht a (hj.trans_lt ha) hb,isolated hp hs h he hv
    (fun m hm ↦ hb.trans_le (hU m hm)) (fun m hm ↦ hb.trans_le (hV m hm)) ha⟩


end Under

end Sea
end Riding
end Defect
end PMix.Fixed
