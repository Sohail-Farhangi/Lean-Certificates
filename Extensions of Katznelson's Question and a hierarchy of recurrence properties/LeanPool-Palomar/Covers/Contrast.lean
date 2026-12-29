module
public import Covers.Shadow

/-! The graph limits of zero records obey a closed alternative. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

variable (C : B.Film)

def watch (z : C.M) := D.eye (B.origin C z)

theorem watch_cont : Continuous (B.watch C) := D.eye_cont.comp (B.origin_cont C)

def alt := {w : C.M × C.M | First B.C (B.watch C w.1) (B.watch C w.2)}
def memLag := {w : C.M × C.M | Second B.C (B.watch C w.1) (B.watch C w.2)}

theorem alt_closed : IsClosed (B.alt C) :=
  first_closed _ ((B.watch_cont C).comp continuous_fst) ((B.watch_cont C).comp continuous_snd)

theorem lag_closed : IsClosed (B.memLag C) :=
  second_closed _ ((B.watch_cont C).comp continuous_fst) ((B.watch_cont C).comp continuous_snd)

theorem contained (k : ℕ) :
    (B.labels.log 0).relation C.move k false ⊆ B.alt C := by
  intro w hw
  refine closure_minimal ?_ (B.alt_closed C) (mem_iInter.mp hw 0)
  rintro ⟨x,y⟩ ⟨n,⟨_,⟨s,_,rfl⟩,_,hs,_,rfl⟩,he⟩
  change C.move _ x = y at he
  subst y
  exact B.first s hs _

def profile (t : ℕ) (x : D.X) := prob (D.row x t)
theorem profile_cont (t : ℕ) : Continuous (profile (D:=D) t) :=
  Answer.Ribbon.prob_cont.comp (D.row_cont t).fst.fst

theorem observed {p : S} {i : ℕ} (hp : p.val (ask i) = true) {z : C.M}
    (he : profile i (B.origin C z) = Belief.Law.point p) :
    (z,C.move (B.labels.L i) z) ∈ B.memLag C := by
  apply B.second i (B.origin C z)
  change (profile i (B.origin C z)).mass _ = _
  rw [he]
  change Belief.Law.hit p.val (Belief.Law.bit (ask i) false) = 0
  exact Belief.Law.hit_no (by simp [hp])

end Katznelson.Eleven.Tempo
end
