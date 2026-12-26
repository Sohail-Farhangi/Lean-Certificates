module
public import IET.ChartLayout

/-! # Compact-interior characterization of realizable first-return data -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open Return

structure Base where
  u : ℝ
  a : ℝ
  pos : 0 < a
  lo : 0 ≤ u
  hi : u + a ≤ 1

def Base.J (B : Base) := Ioo B.u (B.u+B.a)
def Base.coord (B : Base) (z : ℝ) := B.u + B.a*z

variable {ι : Type} [Fintype ι]

def Layout.core (L : Layout ι) (i : ι) (ε : ℝ) :=
  Ioo (L.x i + ε) (L.x i + L.w i - ε)

structure Branch (T : ℝ → ℝ) (B : Base) (s : Set ℝ) (k : ℕ) (d : ℝ) : Prop where
  first : ∀ z ∈ s, First 0 1 T B.J (B.coord z) k
  level : ∀ j ≤ k, ∃ c : ℝ, ∀ z ∈ s, T^[j] (B.coord z) = B.coord z + c
  shift : ∀ z ∈ s, T^[k] (B.coord z) = B.coord (z + d)

structure Approx (T : ℝ → ℝ) (L : Layout ι) (r : ι → ℝ) (ε : ℝ) where
  B : Base
  h : ι → ℕ
  d : ι → ℝ
  small : B.a ≤ ε
  time : ∀ i, |B.a * h i - r i| ≤ ε
  horiz : ∀ i, |d i - (L.y i - L.x i)| ≤ ε
  good : ∀ i, Branch T B (L.core i ε) (h i) (d i)

def Realized (T : ℝ → ℝ) (L : Layout ι) (r : ι → ℝ) :=
  ∀ ε : ℝ, 0 < ε → Nonempty (Approx T L r ε)

end
end IET.Chart
