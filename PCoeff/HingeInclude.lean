module

public import PCoeff.HingeError
public import PCoeff.HingeBand

/-! # Each product band lands in the detection region -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

open Radial
variable {u δ : ℝ}


open Dock Sector

def budget (k : ℕ) (d : ℝ) := (3*k+2)/d

theorem budget_pos (k : ℕ) (hd : 0 < d) : 0 < budget k d := by unfold budget; positivity

theorem Fan.in_packet (L : Fan p i j w) (hd : 0 < d) (hu : 0 < u)
    (ha : u ≤ a) (hb : 2*a ≤ δ) (hδ : δ ≤ 1) :
    band p i j w a u d ⊆ region p (packet p i j w d δ (budget k d * u)) (readWidth w) := by
  rintro ⟨x,y⟩ ⟨hx,z,hz,rfl⟩
  have hp := hu.trans_le ha
  have h₀ := L.spread hu ha (hb.trans hδ) hx
  have h₁ := L.shrink hd (show u/a ∈ Ioc (0:ℝ) 1 from
    ⟨div_pos hu hp,(div_le_one hp).mpr ha⟩) hz
  have he := L.floor hd h₀ h₁
  refine ⟨⟨h₀.pos,h₁.inside⟩,⟨⟨h₁.sign,?_,?_,h₀.low,?_⟩,hd.trans he.1,he.2⟩,h₀.main⟩
  · rw [L.toLoop.height_w]
    exact (mul_le_of_le_one_right hd.le (h₁.cap.le.trans (by norm_num))).trans h₁.floor.le
  · exact (h₀.second.2.trans hb).trans (le_mul_of_one_le_right
      ((by positivity : 0 < 2*a).trans_le hb).le h₀.main.1.le)
  have hh := L.error hu (div_pos hu hp) (div_mul_cancel₀ _ hp.ne') h₀ h₁
  have hb' : budget k d * u * d = (3*k+2)*u := by
    rw [mul_right_comm,budget,div_mul_cancel₀ _ hd.ne']
  have ht := mul_le_mul_of_nonneg_left he.1.le (mul_pos (budget_pos k hd) hu).le
  rw [hb'] at ht
  dsimp only
  linarith only [ht,hh]

end Hinge

end Prism
end PMix.Fixed
