module
public import Revision.Recorder

/-! Safety margins for the old open set, new shifts and finitely many averages. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


variable (A : Model) (L : Finset C(Ω,ℝ)) {ε : ℝ}

def Model.view (A : Model) (F : C(Ω,ℝ)) : C(Spin,ℝ) := F.comp ⟨A.draw,A.draw_cont⟩

def Model.readable (A : Model) (L : Finset C(Ω,ℝ)) (ε : ℝ) : Set Ω :=
  A.paint ⁻¹' A.U ∩ ⋂ F ∈ L, {x | |F (A.paint x) - A.view F (x 0)| < ε}

theorem Model.readable_open : IsOpen (A.readable L ε) := by
  apply (A.op.preimage A.paint_cont).inter
  exact isOpen_biInter_finset fun F _ => isOpen_lt
    ((F.continuous.comp A.paint_cont).sub ((A.view F).continuous.comp (continuous_apply 0))).abs
    continuous_const

theorem Model.next_bound (he : 0 < ε) :
    ∃ δ > 0, (∀ x, approxRun A.q δ x → x ∈ A.readable L ε) ∧
      ∀ z y, dist z y < 2*δ → dist (A.p z) (A.p y) < ε := by
  obtain ⟨α,ha,h⟩ := tube (q:=A.q) (Model.readable_open A L (ε:=ε)) (by
    intro z
    refine ⟨A.ok _,mem_iInter₂.mpr fun F _ => ?_⟩
    change |F (A.draw z) - F (A.draw (run A.q z 0))| < ε
    rw [show run A.q z 0 = z by simp [run],sub_self,abs_zero]
    exact he)
  obtain ⟨β,hb,h'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous A.p.continuous) ε he
  refine ⟨min α (β/2),by positivity,fun x hx => h x
    (fun i => (hx i).trans (min_le_left _ _)),fun z y hz => h' ?_⟩
  exact hz.trans_le (by linarith [min_le_right α (β/2)])

def average (p : ℕ) (F : C(Ω,ℝ)) (x : Ω) := mean fun i : Fin p => F (σ i.val x)
def center (A : Model) (F : C(Ω,ℝ)) := ∫ z, A.view F z ∂law
def zone (A : Model) (L : Finset C(Ω,ℝ)) (ε : ℝ) (p : ℕ) (D : Set ℕ) :=
  A.U ∩ (⋂ d ∈ D, {x : Ω | dist (x d) (x 1) < ε}) ∩
    ⋂ F ∈ L, {x | |average p F x - center A F| < 2*ε}

theorem average_cont (p : ℕ) (F : C(Ω,ℝ)) : Continuous (average p F) :=
  by
    unfold average mean
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (F.continuous.comp (σ.cont i.val))

theorem zone_open (p : ℕ) {D : Set ℕ} (hf : D.Finite) : IsOpen (zone A L ε p D) := by
  have hD : IsOpen (⋂ d ∈ D, {x : Ω | dist (x d) (x 1) < ε}) := by
    have he : D = (↑hf.toFinset : Set ℕ) := hf.coe_toFinset.symm
    rw [he]
    exact isOpen_biInter_finset fun d _ =>
      isOpen_lt ((continuous_apply _).dist (continuous_apply _)) continuous_const
  refine (A.op.inter hD).inter
    (isOpen_biInter_finset fun F _ => ?_)
  exact isOpen_lt ((average_cont _ _).sub continuous_const).abs continuous_const

end Katznelson.ZeroCase
end
