module

public import PCoeff.WakeApart
public import PCoeff.WakeBin
public import PCoeff.WakeColor

/-! # The finite pigeonhole argument for horizontal comparison -/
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


namespace Wake
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]


theorem room.between (ha : room b e a) (hu : room b e u)
    (hv : v ∈ Ioc (min a u) (max a u)) : room b e v := by
  refine ⟨(le_min ha.1 hu.1).trans hv.1.le,?_⟩
  rcases le_max_iff.mp hv.2 with h|h
  · linarith only [ha.2,h]
  linarith only [hu.2,h]

def suite (w e u a b : ℝ) (n : ℕ) :=
  ∀ m : Fin n, room w e (u+m.val*a+b) ∧ room w e (u+(m.val+1)*a)

theorem match_color (Z : Floor W p x z d P) (hτ : 0 < τ)
    (hy : y ∈ Ico 0 (height p z i)) (ht : 0 ≤ t) (ht' : t < M₁*τ)
    (hk : k*M₁ < N) (hs : suite (x i) (buffer |p.jump x i| (height p z i) τ) u a b N)
    {j : ℕ} (hb : b = j*p.jump x i) (ha : N*|a-b| < |p.jump x i|) :
    ∃ m : Fin N, color W P p x i y t (u+m.val*a+b) = color W P p x i y t (u+(m.val+1)*a) := by
  by_contra! hc
  have he : 0 ≤ buffer |p.jump x i| (height p z i) τ := by
    unfold buffer; have hh := Z.high i; positivity
  have aux (m : Fin N) : ∃ v, v ∈ band u a b m.val ∧
      room (x i) (buffer |p.jump x i| (height p z i) τ) v ∧
      ∃ j : Fin k × Fin M₁, Seen W P p x i y τ v j := by
    obtain ⟨hu,hv⟩ := hs m
    obtain ⟨v,hm,r,hr,l,hl⟩ := mark Z (hu.mem he) (hv.mem he) hy ht (hc m)
    obtain ⟨w,hw,hw'⟩ := time_bin hτ ht' hr
    exact ⟨v,hm,hu.between hv hm,(l,w),r,hw,hw',hl⟩
  choose f hf hF β hβ using aux
  obtain ⟨m,n,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt β (by simpa using hk)
  have h₁ := hβ m
  rw [heq] at h₁
  rcases lt_or_gt_of_ne hne with h|h
  · exact apart (hf m) (hf n) h n.isLt hb ha (collide Z (hF m) ((hF n).mem he) hy h₁ (hβ n))
  exact apart (hf n) (hf m) h m.isLt hb ha (collide Z (hF n) ((hF m).mem he) hy (hβ n) h₁)

end Wake
end Riding
end Defect
end PMix.Fixed
