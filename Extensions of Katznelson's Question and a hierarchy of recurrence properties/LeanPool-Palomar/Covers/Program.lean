module
public import Covers.Lag

/-! Uniform realization at multiples of eleven and the signed comparison identity. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom

variable {r : Specs} {P₀ : Set Profile} {P : Plan P₀} {A : Factory r}
    {S : Loom} {Y : Type} [PseudoMetricSpace Y] {f : S.Space → Y}
    {ε : ℝ} {E : S.Engine}

def tol (ε : ℝ) (i : ℕ) := ε/((i:ℝ)+1)

theorem tol_le (h : 0 < ε) (i : ℕ) : tol ε i ≤ ε :=
  div_le_self h.le (by simp)

theorem tol_vanish (ε : ℝ) : Tendsto (tol ε) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

namespace Program
variable (p : Program P A)

def move (s : Jump P A) := sign s.bit (p.low s.i) +
  (p.place s.n s.i s.y s.w - p.place s.n s.i s.x s.v)

structure Runs (E : S.Engine) (f : S.Space → Y) (ε : ℝ) (h : Labels P A) : Prop where
  lag : ∀ i, Near E f (tol ε i) (h.L i) (S.ray (i+1) (p.low i))
  vertex : ∀ n i x v, Near E f ε (sign (P.p n (ask i)) (h.V n i x v))
    (S.ray (start n+i+1) (p.place n i x v))

theorem run (E : S.Engine) (hf : Continuous f) (he : 0 < ε) :
    ∃ h, p.Runs E f ε h := by
  choose L hL using fun i => Near.obtain_nat E hf
    (show 0 < tol ε i by unfold tol; positivity) (i+1) (p.low i)
  choose V hV using fun n i x v => Near.obtain_nat E hf he (start n+i+1) (p.place n i x v)
  refine ⟨⟨L,fun n i x v => sign (P.p n (ask i)) (V n i x v:ℤ)⟩,hL,?_⟩
  intro n i x v
  rw [sign_sign]
  exact hV n i x v

variable {p} {h : Labels P A}

theorem Runs.jump (hr : p.Runs E f ε h) (he : 0 < ε) (s : Jump P A) :
    Near E f (3*ε) (sign s.bit (h.num s)) (S.ray (s.l+1) (p.move s)) := by
  have hc := s.before
  have hL := (hr.lag s.i).enlarge (show s.i+1 ≤ s.l+1 by omega) (p.bound s.i)
  have ha := (hL.sign_it s.bit).add
    ((hr.vertex s.n s.i s.y s.w).sub (hr.vertex s.n s.i s.x s.v))
  rw [Labels.num,sign_add,sign_sub,move,S.ray_add,sub_eq_add_neg (p.place _ _ _ _),
    S.ray_add,S.ray_inv]
  exact ⟨ha.div,ha.ideal,fun x => (ha.close x).trans_le (by linarith [tol_le he s.i])⟩

theorem Runs.comparison (hr : p.Runs E f ε h) (he : 0 < ε) {a d : Jump P A} (hN : a.Next d) :
    Near E f (6*ε) (h.num a - h.num d)
      (S.ray (a.l+1) (p.move a) * S.ray (d.l+1) (p.move d)) := by
  have ha := (hr.jump he a).add (hr.jump he d)
  simp only [hN.1,hN.2.1,sign,Bool.false_eq_true,ite_false,ite_true,← sub_eq_add_neg] at ha
  rwa [show 6*ε = 3*ε+3*ε by ring]

end Program

end Katznelson.Eleven
end
