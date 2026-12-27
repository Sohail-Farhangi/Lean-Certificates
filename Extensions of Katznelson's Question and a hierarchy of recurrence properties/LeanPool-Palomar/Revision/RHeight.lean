module
public import Revision.RStep
public import Revision.UHeight

/-! Finite height with no ergodicity requirement on the compact cover. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



def SkewHeight : ℕ → Process → Prop
  | 0,Y => Subsingleton Y.Y
  | n+1,Y => ∃ Z, SkewHeight n Z ∧ Z.Ergodic ∧ SkewStep Z Y

def SkewRank (n : ℕ) (Y : Process) := ∃ m ≤ n, SkewHeight m Y

theorem CompactStep.skew {Z Y : Process} (s : CompactStep Z Y) : SkewStep Z Y := by
  obtain ⟨K,m,c,g,t,M,b,ν,h,h',h'',⟨p⟩⟩ := s
  let a : Reduction.Raw Z K := ⟨p.c,p.meas,p.add⟩
  exact ⟨K,m,c,g,t,M,b,ν,h,h',h'',a,⟨⟨p.π,p.mp,p.intertwine⟩⟩⟩

theorem Height.skew {n : ℕ} {Y : Process} (h : Height n Y) : SkewHeight n Y := by
  induction n generalizing Y with
  | zero => exact h
  | succ n ih =>
    obtain ⟨Z,hz,he,hs⟩ := h
    exact ⟨Z,ih hz,he,hs.skew⟩

end Katznelson.Lifting
end
