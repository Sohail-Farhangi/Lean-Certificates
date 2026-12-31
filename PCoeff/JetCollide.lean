module

public import PCoeff.JetLimit
public import PCoeff.JetTraced

/-! # One tracked label suffices for excursions of arbitrary length -/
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


namespace Jet
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}


theorem collide (Z : Floor W p x z d P) (hτ : 0 ≤ τ)
    (hu : room (x i) ρ u) (hv : room (x i) ρ v)
    (hw : room (x i) (buffer |p.jump x i| (height p z i) τ) u)
    (hy : y ∈ Ico 0 (height p z i))
    (h₁ : Seen W P p x i y t τ ρ u l) (h₂ : Seen W P p x i y t τ ρ v l) :
    ∃ n : ℤ, v-u = n*p.jump x i := by
  obtain ⟨a,ha,he,w,hw',he',hC⟩ := h₁
  obtain ⟨b,hb,hf,w',hw'',hf',hC'⟩ := h₂
  have he₀ : W.V.move (a-b) (P (L p x i+u) y) = P (L p x i+v) y := by
    apply (W.V.move b).injective
    rw [← W.V.add,sub_add_cancel,he,hf]
  have hs (h : |a-b| ≤ τ) :=
    whole Z hw (hv.mem ((abs_nonneg _).trans hw')) hy h he₀
  rcases lt_trichotomy a b with h|h|h
  · have hr : W.V.move (b-a) (P (L p x i+v) y) = P (L p x i+u) y := by
      apply (W.V.move a).injective
      rw [← W.V.add,sub_add_cancel,hf,he]
    rcases hf'.limit Z hy hC' hu hw'' ⟨sub_pos.mpr h,(sub_le_self _ ha.1.le).trans hb.2⟩
      (sub_lt_self _ ha.1) hr with ht|⟨n,hn⟩
    · exact hs (by rwa [abs_of_neg (sub_neg.mpr h),neg_sub])
    exact ⟨-n,by rw [Int.cast_neg,neg_mul,← hn,neg_sub]⟩
  · exact hs (by rw [h,sub_self,abs_zero]; exact hτ)
  exact (he'.limit Z hy hC hv hw' ⟨sub_pos.mpr h,(sub_le_self _ hb.1.le).trans ha.2⟩
    (sub_lt_self _ hb.1) he₀).elim (fun ht ↦ hs (by rwa [abs_of_pos (sub_pos.mpr h)])) id

end Jet
end Riding
end Defect
end PMix.Fixed
