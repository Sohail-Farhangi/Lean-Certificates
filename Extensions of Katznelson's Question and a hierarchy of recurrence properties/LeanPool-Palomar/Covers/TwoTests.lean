module
public import Covers.Reversal
public import Covers.TestsAt

/-! The two tests with the phase signs of the manuscript, after one fixed isometric change of frame. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

open Gears.UnitAt FiniteRotation FourCopies

def framed (z : Pair) : Pair := (z.1,FourCopies.frame*z.2)

theorem framed_dist (a b : Pair) : dist (framed a) (framed b) = dist a b := by
  simp only [Prod.dist_eq,framed,spin_left]

/-- At every translate and with the same error budget. The comparison
time is signed (zero record minus one record). -/
theorem lemma25_2 (x : D.X) (n : ℤ) :
    let out := fun k => framed (B.reading x k)
    (∀ a d : Jump D.P D.A, a.Next d →
      Turned B.C.ε (out n) (out (n+(B.labels.num a - B.labels.num d)))) ∧
    (∀ a : Jump D.P D.A, a.bit = false →
      dist (out (n + B.labels.num a)).1 (quarter*(out n).1) < B.C.ε ∨
      dist (out (n + B.labels.num a)).2 (out n).2 < B.C.ε) ∧
    dist (out n) (out (n+1)) < B.C.ε ∧
    ∀ i, dist (out (n + B.labels.L i))
      (framed (D.eye ((D.L.ray (i+1) (lone i)).home (B.flow n x)))) <
        tol (B.C.ε/32) i := by
  obtain ⟨ha,hb,hc,hd⟩ := B.two_tests x n
  dsimp only
  refine ⟨?_,?_,by rwa [framed_dist],fun i => by rw [framed_dist]; exact hd i⟩
  · intro a d h
    rcases ha _ _ h with hh|hh
    · exact Or.inl hh
    right
    simp only [framed]
    rw [FourCopies.reversed _ quarter _ (root 4) rfl]
    exact hh
  intro a h
  have ht := half_lt_self B.C.tol
  rcases hb a h with hh|hh
  · exact Or.inl (hh.trans_lt ht)
  right
  simp only [framed,spin_left]
  exact hh.trans_lt ht

theorem pure_one (i : ℕ) (x : D.X) (h : (prob (D.row x i)).mass (Answer.test (i,false)) = 0) :
    let u := framed (D.eye x)
    let v := framed (B.reading x (B.labels.L i))
    dist v.1 u.1 ≤ B.C.ε/4 ∧ dist v.2 (quarter * u.2) ≤ B.C.ε/4 := by
  have ht := B.second i x h
  refine ⟨ht.1,?_⟩
  simp only [framed]
  rw [FourCopies.straight _ quarter _ (root 4) rfl]
  exact ht.2

end Katznelson.Eleven.Tempo
end
