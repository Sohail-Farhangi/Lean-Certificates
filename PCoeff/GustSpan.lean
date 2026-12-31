module

public import PCoeff.GustClean
public import PCoeff.GustRelative

/-! # Propagation outside a set of known relative length -/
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


namespace Gust
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}

open Windward
variable {n₂ : ℤ} {ε : ℝ}


def Bank (x : Fin k → ℝ) (p : Rows (Fin k)) (i : Fin k) :=
  Ico (x i/4) (x i/4+|p.jump x i|)

def Span (W : Axes μ) (p : Rows (Fin k)) (x z : Fin k → ℝ) (P : ℝ → ℝ → X)
    (l : Fin k) (β : Bool) (F : Set ℝ) :=
  {q | ∃ u ∈ Bank x p l, u ∉ F ∧ ∃ r : ℝ, 0 ≤ r ∧
    PathCost.Open W P p x z l β u 0 r ∧ W.V.move r (P (L p x l+u) 0) = q}

theorem propagate (Z : Floor W p x z d P) (hd : 0 < d) (hA : Calibrated Z hm K)
    (hK : 0 ≤ K) (hx : Independent x)
    (hk : k < N) (he : 0 < |s|) (hg : 0 < |p.jump x l|) (hl : |p.jump x l| ≤ N*|s|)
    (hw : 4*|p.jump x l| ≤ x l) (hb : 4*(need N*|s|) ≤ x l)
    (hf : Keel.Facing β (L p x l) (R p x l)) (t : ℝ) :
    ∃ n : ℕ, 0 < n ∧ |n*p.jump x l| ≤ (N+1)*|s| ∧
    ∃ F : Set ℝ, MeasurableSet F ∧ F ⊆ Bank x p l ∧
      x l * height p z l * volume.real F ≤ 8*K*↑(N*N:ℕ)*error W s t*|p.jump x l| ∧
      Span W p x z P l β F ∩ miss W (-(n:ℝ)*p.jump x l) (-(n:ℝ)*height p z l) ⊆
        stain W s t (-(n:ℝ)*height p z l) (N*N) := by
  obtain ⟨n,hn,ha,hm'⟩ := Windward.select (by omega : 0 < N) he hg hl hf
  have hb' : 4*(↑(N*N:ℕ)*|s|) ≤ x l := by
    apply le_trans _ hb
    gcongr
    rw [Nat.cast_mul,need]
    linarith [Nat.cast_nonneg (α:=ℝ) N]
  refine ⟨n,hn,ha,_,measurable_lanes hm W p x l s t (x l/4) (N*N),inter_subset_left,
    relative Z hA hg hw hb' hK t,?_⟩
  rintro _ ⟨⟨u,hu,hu',r,hr,ho,rfl⟩,hq⟩
  have hy : (0:ℝ) ∈ Ico 0 (height p z l) := ⟨le_rfl,Z.high l⟩
  have ha' := central_room hw hb hu
  by_contra hc
  exact sweep Z hd hx hk (by linarith only [hg,hw]) hf hm' ha' hy hr ho
    (clean Z ha' hy ha (fun h ↦ hu' ⟨hu,h⟩)) hc hq

end Gust
end Riding
end Defect
end PMix.Fixed
