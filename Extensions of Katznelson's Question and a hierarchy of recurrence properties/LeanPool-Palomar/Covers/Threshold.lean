module
public import Covers.DialClock
public import Covers.Area

/-! An independent threshold in the safe interval; its endpoints can be included. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

def threshold (x : D.X) : ℝ := B.C.τ / 2 * (3 + (coin (D.base x 0 0)).val)

theorem threshold_cont : Continuous B.threshold :=
  by
    have h : Continuous (fun x : D.X => D.base x 0) := (continuous_apply (0:ℕ)).comp D.base_cont
    have h' : Continuous (fun x : D.X => D.base x 0 0) := (continuous_apply (0:ℕ)).comp h
    exact continuous_const.mul (continuous_const.add (coin_cont.comp h').subtype_val)

theorem bounds (x : D.X) : B.C.τ ≤ B.threshold x ∧ B.threshold x ≤ 2 * B.C.τ := by
  obtain ⟨h1,h2⟩ := abs_le.mp (coin (D.base x 0 0)).property
  unfold threshold
  constructor <;> nlinarith [B.C.pos]

def gap (z : Room D) := val B.C (name z.2) (D.eye z.1) - B.threshold z.1

theorem gap_cont : Continuous B.gap := by
  have h : Continuous (fun z : Room D => val B.C (name z.2) (D.eye z.1)) := by
    rw [continuous_iff_continuousAt]
    intro z
    apply (((pass_cont B.C.toAtlas (name z.2)).comp (D.eye_cont.comp
      continuous_fst)).continuousAt (x:=z)).congr
    filter_upwards [(show Continuous (fun w : Room D => w.2) from continuous_snd).continuousAt.eventually (isOpen_discrete {z.2} |>.mem_nhds rfl)] with w hw
    change w.2 = z.2 at hw
    dsimp only [comp_apply]
    rw [hw]; rfl
  exact h.sub (B.threshold_cont.comp continuous_fst)

theorem within (z : Room D) : ∃ j : Fin 11, 0 < B.gap (B.time j.val z) := by
  obtain ⟨i,hi⟩ := B.C.hit (D.eye z.1)
  obtain ⟨j,hj⟩ := turn_to z.2 i
  refine ⟨j,?_⟩
  rw [gap,both]
  simp only [hj,B.beat_at,val]
  have h := (abs_lt.mp (B.C.close i _ _ (B.brake j z.1))).2
  linarith [(B.bounds ((B.T^j.val).home z.1)).2]

theorem no_both {a d : Jump D.P D.A} (h : a.Next d) (z : Room D)
    (hx : 0 ≤ B.gap z) :
    B.gap (B.time (B.labels.num a - B.labels.num d) z) < 0 := by
  rw [gap,both]
  simp only [on_time (B.ok.comparison (div_pos B.C.tol (by norm_num)) h).div]
  by_contra! he
  exact repel B.C (B.separate h z.1) (name z.2)
    ((B.bounds _).1.trans (sub_nonneg.mp hx)) ((B.bounds _).1.trans (sub_nonneg.mp he))

end Katznelson.Eleven.Tempo
end
