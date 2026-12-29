module
public import Covers.Threshold
public import Covers.Sweep

/-! Moving the unused zeroth coordinate leaves the entire root test unchanged. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

def shade (s : Torus) : Deck := fun t j => if t = 0 ∧ j = 0 then s else 0
theorem shade_finite (s : Torus) : FiniteAt 1 (shade s) :=
  fun _ h => funext fun _ => ite_eq_right fun he => (Nat.ne_of_gt h) he.1

def tune (D : Device S) (x : D.X) (s : Torus) := D.L.act 1 _ (shade_finite s) x

theorem tune_cont (D : Device S) : Continuous (uncurry (tune D)) := by
  have h : Continuous (fun p : D.X × Torus => shade p.2) := by
    apply continuous_pi; intro t
    apply continuous_pi; intro j
    by_cases he : t = 0 ∧ j = 0
    · simp only [shade,ite_eq_left he]; exact continuous_snd
    simp only [shade,ite_eq_right he]; exact continuous_const
  exact D.L.move_cont h continuous_fst (fun _ => shade_finite _)

theorem shade_eye (x : D.X) (s : Torus) : D.eye (tune D x s) = D.eye x := by
  have hf : D.row (tune D x s) 1 = D.row x 1 :=
    D.L.act_st (ha:=shade_finite s) x le_rfl
  have hq : quiet (shade s 0) := fun _ hj => ite_eq_right fun h => by have := h.2; omega
  have hb : D.base (tune D x s) = shade s + D.base x := rfl
  rw [Device.eye,Device.eye,D.update,D.update x,hf,hb,Pi.add_apply,Device.state,Device.state,
    fill_eq _ _ hq]
  simp [Device.read,front,shade]

theorem thin_fiber (i : Index) (x : D.X) :
    {s : Torus | val B.C i (D.eye (tune D x s)) = B.threshold (tune D x s)}.Finite := by
  let y := D.base x 0 0
  have h : ch 1 y ≠ 0 := norm_ne_zero_iff.mp (by rw [ch_norm]; exact one_ne_zero)
  refine (line h (val B.C i (D.eye x) / (B.C.τ / 2) - 3)).subset ?_
  intro s hs
  change val B.C i (D.eye (tune D x s)) = B.threshold (tune D x s) at hs
  have hb : D.base (tune D x s) 0 0 = y + s := by
    change shade s 0 0 + y = y+s
    simp [shade,add_comm]
  simp only [shade_eye,threshold,hb,coin,ch_add'] at hs
  rw [mem_ofPred_eq,hs]
  have he : B.C.τ / 2 ≠ 0 := (div_pos B.C.pos (by norm_num : (0:ℝ) < 2)).ne'
  rw [mul_div_cancel_left₀ _ he]
  ring

theorem thin {μ : ProbabilityMeasure D.X} (h : B.flow.InvariantLaw μ) (i : Index) :
    (μ : Measure D.X) {x | val B.C i (D.eye x) = B.threshold x} = 0 :=
  swept _ (tune D) (tune_cont D)
    (fun s => B.E.stable h (g:=D.L.turn _ _ (shade_finite s)) ⟨_,_,_,rfl⟩)
    (isClosed_eq ((pass_cont _ _).comp D.eye_cont) B.threshold_cont).measurableSet
    (thin_fiber B i)

end Katznelson.Eleven.Tempo
end
