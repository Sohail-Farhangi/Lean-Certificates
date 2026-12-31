module

public import PCoeff.GullyTrim

/-! # External sums separate low post heights -/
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

open Prism.Hinge.Strand.Basin.Moor.Loch.Point Cove
namespace Gully
variable {S Z : Finset (Fin k)} {τ : ℝ} {D₁ D₂ : List (Fin k)}


def Stand (B : List (Fin k)) (S : Finset (Fin k)) (z : Fin k → ℝ) (c : ℝ) :=
  ∀ Z ⊆ B.toFinset \ S, Z.Nonempty → 2*c + k*c < |∑ m ∈ Z, z m|

theorem Stand.apart (h : Stand B S z c) (hn : B.Nodup) (hc : 0 ≤ c)
    (hv : ∀ m ∈ B, m ∈ S → |z m| ≤ c)
    (he : B = U++D₁++V) (hh : ∃ n ∈ D₁, n ∉ S) : 2*c < |spanLen D₁ z| := by
  have hD : D₁.toFinset ⊆ B.toFinset := by
    intro n hn
    exact List.mem_toFinset.mpr (by rw [he]; simp [List.mem_toFinset.mp hn])
  have hN : D₁.Nodup := by
    rw [he] at hn
    exact (List.nodup_append'.mp (List.nodup_append'.mp hn).1).2.1
  have h' : (D₁.toFinset \ S).Nonempty := by
    obtain ⟨n,hn,ht⟩ := hh
    exact ⟨n,by simp [hn,ht]⟩
  by_contra! hd
  have hh' := trim_sum (S:=D₁.toFinset ∩ S) hN hc (fun m hm ↦ hv _
    (List.mem_toFinset.mp (hD (Finset.mem_inter.mp hm).1)) (Finset.mem_inter.mp hm).2) hd
  rw [show D₁.toFinset \ (D₁.toFinset ∩ S) = D₁.toFinset \ S by ext; simp] at hh'
  exact (h _ (fun _ hm ↦ Finset.mem_sdiff.mpr
    ⟨hD (Finset.mem_sdiff.mp hm).1,(Finset.mem_sdiff.mp hm).2⟩) h').not_ge hh'

theorem Stand.neg (h : Stand B S z c) : Stand B S (-z) c := by
  intro Z hz he
  simpa using h Z hz he

end Gully

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
