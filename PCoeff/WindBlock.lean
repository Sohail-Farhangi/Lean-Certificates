module

public import PCoeff.WindDistinct

/-! # A pure terminal displacement cannot be realized in another column -/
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


namespace Windward
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix

theorem block (hp : p.Valid) (hw : ∀ m, 0 < x m) (hz : ∀ m, 0 < height p z m)
    (hs : Simple p) (hx : Independent x) (hi : Terminal p.top l ∨ Terminal p.bottom l)
    (hn : 0 < N) (ha : a ∈ piece p.top x j) (hb : b ∈ piece p.top x j)
    (hU : follows p x U a b) (he : b = a + (N:ℝ)*p.jump x l) :
    l = j := by
  obtain ⟨V,hv⟩ := Wake.word [] l N
  simp only [pole,product,List.map_nil,List.prod_nil,one_mulVec] at hv
  have hf : height p (vector U) = height p (vector V) := by
    apply read_grid hx (grid_height _ (vector_grid _)) (grid_height _ (vector_grid _))
    rw [dotProduct_comm x,dotProduct_comm x,← Arc.dual hp,← Arc.dual hp,hv,
      dotProduct_smul,dotProduct_single,mul_one,smul_eq_mul]
    exact add_left_cancel ((Edge.endpoint hp hw hU).symm.trans he)
  have hc : height p (vector U-vector V) = 0 := by
    change row p _ = 0
    rw [map_sub,sub_eq_zero]
    exact hf
  have ht := Deck.power_sign (f:=vector V) hp hi
    ⟨N,hn,by rw [hv]; exact map_smul (row p) _ _⟩
  have hC := Flint.constant hp hw hU (Flint.directed hp hw hc ht) ha hb
  change row p (vector U) = row p (vector V) at hf
  rw [hC,hv,map_smul,map_smul] at hf
  exact distinguish hp hz hs hn hf.symm

end Windward
end Riding
end Defect
end PMix.Fixed
