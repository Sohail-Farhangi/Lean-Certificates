module
public import Covers.Shade
public import Covers.Push

/-! Invariance on the clock extension implies invariance at each individual level. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

def raise (g : Motion D.X) : Motion (Room D) := g.home.prodCongr (Homeomorph.refl _)

theorem raise_cont (D : Device S) : Continuous (raise (D:=D)) := by
  have h : Continuous (fun g : Motion D.X => Motion.front (raise g)) :=
    (⟨_,(eval_cont continuous_fst continuous_snd.fst).prodMk
      continuous_snd.snd⟩ : C(Motion D.X × Room D, Room D)).curry.continuous
  rw [emb.continuous_iff]
  exact h.prodMk (h.comp continuous_inv)

variable {μ : ProbabilityMeasure (Room D)}
theorem levels (h : B.time.InvariantLaw μ) :
    MeasurePreserving (raise B.T).home (μ:Measure (Room D)) μ := by
  have hc : IsClosed {g : Motion D.X | MeasurePreserving (raise g).home
      (μ:Measure (Room D)) μ} := (closed_preserving μ).preimage (raise_cont D)
  apply closure_minimal _ hc B.E.approx
  intro g hg
  apply closure_minimal _ hc (B.E.mult hg)
  rintro _ ⟨n,rfl⟩
  have e : B.time (↑(11*n:ℕ)) = (raise (B.T ^ (11*n:ℕ))).home := by
    funext z
    rw [both,beat_at,on_time (by exact_mod_cast dvd_mul_right 11 n)]
    rfl
  change MeasurePreserving (raise (B.T ^ (11*n:ℕ))).home (μ:Measure (Room D)) μ
  rw [← e]
  exact h _

theorem repeat_preserve (h : B.time.InvariantLaw μ) (j : ℕ) :
    MeasurePreserving (raise (B.T^j)).home (μ:Measure (Room D)) μ := by
  induction j with
  | zero => rw [pow_zero]; exact MeasurePreserving.id _
  | succ n ih => rw [pow_succ]; exact ih.comp (B.levels h)

def offset (v : Clock) (z : Room D) := (z.1,z.2-v)
theorem offset_cont (v : Clock) : Continuous (offset (D:=D) v) :=
  continuous_fst.prodMk ((continuous_of_discreteTopology (f:=fun w : Clock => w-v)).comp
    continuous_snd)


theorem offsets (h : B.time.InvariantLaw μ) (v : Clock) :
    MeasurePreserving (offset v) (μ:Measure (Room D)) μ := by
  have e : offset (D:=D) v = B.time (-(v.val:ℤ)) ∘ (raise (B.T ^ v.val)).home := by
    funext z
    change (z.1,z.2-v) = B.time _ ((B.T^v.val).home z.1,z.2)
    rw [both]
    change (_,_) = (B.flow (-v.val) ((B.T^v.val).home z.1), ((↑(-(v.val:ℤ)):Clock)+z.2))
    rw [← B.beat_at,← System.add,neg_add_cancel,System.zero,Int.cast_neg,Int.cast_natCast,
      ZMod.natCast_zmod_val,sub_eq_add_neg,add_comm z.2]
  rw [e]
  exact (h _).comp (B.repeat_preserve h _)

end Katznelson.Eleven.Tempo
end
