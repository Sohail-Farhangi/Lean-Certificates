module

public import PCoeff.PathOpen

/-! # Starting earlier in the same visit does not create an additional entry -/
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


namespace PathCost
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


theorem Open.before (ho : Open W P p x z l β u y t)
    (Z : Floor W p x z d P) (hx : Independent x)
    (hg : |p.jump x l| ≤ x l) (hf : Keel.Facing β (L p x l) (R p x l))
    (hu : u ∈ Ico 0 (x l)) (hy : y ∈ Ico 0 (height p z l))
    (hv : a ∈ Icc 0 t) : Open W P p x z l β u y a := by
  obtain ⟨j,v,b,hv',hb,he,hc⟩ := ho
  obtain ⟨o,_,h₀⟩ := Finset.exists_min_image Finset.univ (height p z) ⟨l,Finset.mem_univ l⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((y+a)/height p z o)
  have hn' := (div_lt_iff₀ (Z.high o)).mp hn
  obtain ⟨i,w,s,c,hw,hs,h₁,h₂,h₃,_⟩ :=
    PathCost.flight Z hg hf (fun m ↦ h₀ m (Finset.mem_univ m)) hu hy hv.1 hn'
  have hh : W.V.move (t-a) (P (L p x i+w) s) = P (L p x j+v) b := by
    rw [← h₁,← W.V.add,add_sub_cancel,he]
  obtain ⟨c',ha,h₄,_⟩ := PathCost.count Z hg hf hw hs hv' hb (sub_nonneg.mpr hv.2) hh
  have h₅ := h₃.join h₄
  rw [show w-u+(v-w) = v-u by ring] at h₅
  have h₆ : c = 0 := by linarith only [Count.unique hx h₅ hc,h₂,ha]
  exact ⟨i,w,s,hw,hs,h₁,h₆ ▸ h₃⟩

end PathCost
end Riding
end Defect
end PMix.Fixed
