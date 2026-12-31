module

public import PCoeff.EdgeSeparate

/-! # The inverted test at a bottom neighbor -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}


structure BackBreak (p : Rows (Fin k)) (x : Fin k → ℝ) (i j : Fin k) : Prop where
  eq : position p.bottom x i + x i = position p.bottom x j
  ne : p.jump x i ≠ p.jump x j
  bal : Balanced p i j

theorem retro (hp : p.Valid) (hx : ∀ i, 0 < x i) (h : BackBreak p x i j)
    (hs : Separated p z) (ha : a ∈ Set.Ioc 0 (x i))
    (hu : follows p x w (position p.top x j-a) (position p.bottom x j-a)) :
    cost z w ≠ z j := by
  intro he
  have h₁ := hs w [j] (he.trans (cost_one _ _).symm)
  obtain ⟨v,hv,hb⟩ := h.bal
  have ht : position p.top x i + (x i-a) ∈ piece p.top x i :=
    ⟨by linarith only [ha.2],by linarith only [ha.1]⟩
  have hf : follows p x [i] (position p.top x i+(x i-a)) (position p.bottom x j-a) := by
    rw [follows,follows,hp.iet_apply hx ht]
    exact ⟨ht,by linarith only [h.eq]⟩
  have hc : cost (height p v) w = cost (height p v) [i] :=
    (roof_eq hp h₁ v).trans ((cost_one _ j).trans (hb.symm.trans (cost_one _ _).symm))
  have e := start_unique hp hx hv hu hf hc
  apply h.ne
  unfold Rows.jump
  linarith only [e,h.eq]

end Edge

end PMix.Fixed
