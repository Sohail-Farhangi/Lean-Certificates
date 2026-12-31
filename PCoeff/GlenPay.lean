module

public import PCoeff.GlenPrice
public import PCoeff.GlenSpan
public import PCoeff.GlenDepart
public import PCoeff.WindLinks

/-! # The last departure pays either base length or full transported area -/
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

omit [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}


def Toll (p : Rows (Fin k)) (x z : Fin k → ℝ) (P : ℝ → ℝ → X)
    (l : Fin k) (e : ℝ) (G : Set ℝ) (A : Set X) :=
  ∀ (U : List (Fin k)) j a v,
    follows p x (l::U) (L p x l+a) (L p x j+v) → l ∉ U → j ≠ l →
    room (x j) e v → a ∉ G → ∀ y ∈ Ico 0 (height p z j), P (L p x j+v) y ∈ A

theorem pay (Z : Floor W p x z d P) (hd : 0 < d) (hA : Calibrated Z hm K)
    (hK : 0 ≤ K) (hs : Simple p) (hx : Independent x)
    (hi : Terminal p.top l ∨ Terminal p.bottom l)
    (hk : k < N) (he : 0 < |s|) (hg : 0 < |p.jump x l|) (hl : |p.jump x l| ≤ N*|s|)
    (hw : 4*|p.jump x l| ≤ x l) (hb : 4*(need N*|s|) ≤ x l) (t : ℝ) :
    ∃ G : Set ℝ, MeasurableSet G ∧ volume G ≠ ∞ ∧
      x l * height p z l * volume.real G ≤ 16*K*↑(N*N:ℕ)*error W s t*|p.jump x l| ∧
      ∃ A : Set X, MeasurableSet A ∧ μ.real A ≤ 4*↑(N*N:ℕ)*error W s t ∧
        Toll p x z P l ((N+1)*|s|) G A := by
  obtain ⟨β,hf⟩ : ∃ β, Keel.Facing β (L p x l) (R p x l) := by
    rcases le_total (L p x l) (R p x l) with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  obtain ⟨n,hn,hn',F,hF,hsub,hmF,hs'⟩ := propagate Z hd hA hK hx hk he hg hl hw hb hf t
  obtain ⟨G,hG,hfin,hmG,hG'⟩ := price hg hw hF
    (measure_ne_top_of_subset hsub measure_Ico_lt_top.ne)
  refine ⟨G,hG,hfin,?_,_,measurable_stain W s t (-(n:ℝ)*height p z l) (N*N),stain_le ..,?_⟩
  · have hh := mul_le_mul_of_nonneg_left hmG (mul_nonneg (Z.widths l).le (Z.high l).le)
    linarith only [hh,hmF]
  intro U j a v h hU hj hv ha y hy
  have hv' := hv.mem (by positivity)
  obtain ⟨ha',hz⟩ := depart Z.valid Z.widths h hU hj hv'
  obtain ⟨u,hu,hu',m,hm'⟩ := hG' a ha' hz ha
  have hv₀ := (hv.shift (a:=-(n:ℝ)*p.jump x l) (e':=0)
    (by rw [add_zero,neg_mul,abs_neg]; exact hn')).mem le_rfl
  exact hs' ⟨Glen.span Z hw hf hu hu' hm' h hU hj hv' hy,
    Windward.incompatible Z hs hx hi hn hj.symm hv' hv₀ hy⟩

end Glen
end Riding
end Defect
end PMix.Fixed
