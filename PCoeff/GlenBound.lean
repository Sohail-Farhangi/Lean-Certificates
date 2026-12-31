module

public import PCoeff.GlenRun
public import PCoeff.MeterArea

/-! # Paying for a fresh entry set in the terminal column -/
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


namespace Glen
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}


theorem bound [StandardBorelSpace X] (Z : Floor W p x z d P)
    (hc : Calibrated Z hm K) (hK : 0 ≤ K)
    (hg : 0 < |g|) (hw : 8*|g| ≤ x i) (he : 0 ≤ e) (he' : 8*e ≤ x i)
    (hF : MeasurableSet F) (hs : F ⊆ Fresh (x i) g)
    (h : ∀ v ∈ F, ∀ n : ℕ, room (x i) e (v+n*g) →
      ∀ y ∈ Ico 0 (height p z i), P (L p x i+(v+n*g)) y ∈ A) :
    x i * height p z i * volume.real F ≤ 8*K*μ.real A*|g| := by
  obtain ⟨m,hm',hm₀⟩ := middle hg hw he'
  have hr : MeasurableSet (run F g m) :=
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
      hF.preimage (measurable_id'.add_const _)
  have h₁ : ∀ w ∈ run F g m, room (x i) e w ∧
      ∀ y ∈ Ico 0 (height p z i), P (L p x i+w) y ∈ A := by
    intro w hw
    obtain ⟨n,hn,hv⟩ := Set.mem_iUnion₂.mp hw
    let v := w + -((↑(m+n:ℕ):ℝ)*g)
    have hv' : v ∈ F := hv
    have ha := hm₀ v (hs hv') n (Finset.mem_range.mp hn)
    have hb := h _ hv' _ ha
    have hw' : v+(↑(m+n:ℕ):ℝ)*g = w := by unfold v; ring
    rw [hw'] at ha hb
    exact ⟨ha,hb⟩
  have h₂ : Meter.inside P p x z i (run F g m) ⊆ A := by
    rintro _ ⟨v,hv,y,hy,rfl⟩
    exact (h₁ v hv).2 y hy
  have h₃ := mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) h₂) hK
  rw [Meter.area hc hr (fun w hw ↦ (h₁ w hw).1.mem he),run_size hF hs] at h₃
  linarith only [mul_le_mul_of_nonneg_right hm' (mul_nonneg (Z.high i).le
    (show 0 ≤ volume.real F from measureReal_nonneg)),mul_le_mul_of_nonneg_right h₃ hg.le]

end Glen
end Riding
end Defect
end PMix.Fixed
