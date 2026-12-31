module

public import PCoeff.PrincipalPick
public import PCoeff.PlumeCriterion

/-! # Every principal event with sufficient separation has a summable profile -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Ports
open Prism
variable {l h : Fin k}

open Barrier
variable {ε : ℝ}

variable {δ : ℝ} {S : Finset (Fin k)}

namespace Principal
variable (T : Principal p x z i j B C ε)
include T

open Plume

theorem profile (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (hi : x i ∈ Ioc (1:ℝ) 2) (hu : 0 < u) (ht : ε = u * (height p z ⬝ᵥ x))
    (ha : height p z ⬝ᵥ x ≤ 1) (hb : height p z ⬝ᵥ x < 2*(height p z i * x i))
    (hd : 2*spanLen C x < x i) (hw : 4*slack k*u < spanLen C x) :
    ∃ Q : Plan k, Q.win = i ∧ Q.main = j ∧ Q.Profile p (slack k*u) x z := by
  obtain ⟨Q,h₁,h₂,hc,hr,hv⟩ := T.pick hk ho
  have hz := Cavity.winning_cap T.pos T.room ha hi.1
  have hp : 0 < height p z i := pos_of_mul_pos_right
    ((mul_nonneg (by norm_num) T.toDeal.positive).trans_lt T.high.2)
    (show 0 ≤ alpha p x i j from measureReal_nonneg) |>.trans_le
      (by rw [height_roof,roof]; linarith only [show 0 ≤ -R p z i from T.room.2 i])
  have he : ε ≤ u := ht.trans_le (mul_le_of_le_one_right hu.le ha)
  have hs : 10 ≤ slack k := by unfold slack; linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have h₀ : 10*ε ≤ slack k*u := mul_le_mul hs he T.toDeal.positive (slack_pos k).le
  have hw' := T.close_width
  refine ⟨Q,h₁,h₂,T.pos,T.room,?_,?_,?_,?_,?_,?_⟩
  · rw [h₁]; exact ⟨hi,T.signed_pin.trans (hz.trans (by norm_num))⟩
  · rw [h₂]; exact ⟨by linarith only [hw,hw'.2],by linarith only [hd,hw'.1,hi.2],
      by linarith only [T.signed_pair,hz]⟩
  · intro m hm
    refine ⟨(hc m hm).1,le_of_mul_le_mul_left ((hc m hm).2.trans ?_) hp⟩
    have h' := mul_le_mul_of_nonneg_left hi.2 hp.le
    have hx : height p z ⬝ᵥ x ≤ 4*height p z i := by linarith only [hb,h']
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_left hx (mul_pos (slack_pos k) hu).le]
  · rw [h₂]; linarith only [hr,h₀,T.toDeal.positive]
  · rw [h₂]; exact hv.trans h₀
  intro m hm
  rw [Q.outer_at,h₁,h₂] at hm
  have hy := mul_le_mul_of_nonneg_left he (slack_pos k).le
  exact (T.exterior hm.2 hm.1).imp (fun h ↦ h.trans hy) (fun h ↦ h.trans hy)

end Principal

end Ports

end Riding

end Defect

end PMix.Fixed
