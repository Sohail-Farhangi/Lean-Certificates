module
public import Covers.Fan

/-! Eleven simultaneous odd tests. On a unit sphere every level lies in finitely many proper plane sections. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Charts
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

def read (g : ℝ → ℝ → Values) (i : Index) (x : Vec) : ℝ :=
  if side i then g (x 0) (x 1) i - x 2 else x 2 - g (x 0) (x 1) i

def NoPlanes (μ : Measure Vec) := ∀ (p q r c : ℝ),
    (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) → μ {x | p*x 0 + q*x 1 + r*x 2 = c} = 0

def ThinLevels (f : Vec → ℝ) := ∀ μ, NoPlanes μ → ∀ c, μ {x | f x = c} = 0

theorem read_thin {g : ℝ → ℝ → Values} (hg : Segments g) (i : Index) :
    ThinLevels (read g i) := by
  obtain ⟨A,hA,h⟩ := hg
  intro μ hm c
  let R (p : ℝ × ℝ) (d : ℝ) := {x : Vec | p.1*x 0 + p.2*x 1 + (-1)*x 2 = d}
  have hn (p d) : μ (R p d) = 0 := hm _ _ _ _ (Or.inr (Or.inr (by norm_num)))
  let _ : Countable A := hA.countable
  refine measure_mono_null (t:=⋃ p : A, R p.val c ∪ R p.val (-c)) ?_
    (measure_iUnion_null (fun p => measure_union_null (hn _ _) (hn _ _)))
  intro x hx
  obtain ⟨p,hp,e⟩ := h (x 0) (x 1) i
  refine mem_iUnion.mpr ⟨⟨p,hp⟩,?_⟩
  change read g i x = c at hx
  unfold read at hx
  rw [e] at hx
  change p.1 * x 0 + p.2 * x 1 + (-1) * x 2 = c ∨
    p.1 * x 0 + p.2 * x 1 + (-1) * x 2 = -c
  split at hx
  · left; linarith
  right; linarith

theorem row_thin (i : Index) : ThinLevels (atV (row i)) := by
  have ne : ∀ k : Index, (row k).1 ≠ 0 := by decide +kernel
  intro μ h c
  exact h _ _ _ c (.inl (by exact_mod_cast (ne i)))

theorem rd_cont {g : ℝ → ℝ → Values} (hg : Continuous (uncurry g)) (i : Index) :
    Continuous (read g i) := by
  have ht : Continuous (fun x : Vec => (x 0,x 1)) := (continuous_apply 0).prodMk (continuous_apply 1)
  have hc : Continuous (fun x : Vec => g (x 0) (x 1) i) :=
    (continuous_apply i).comp (hg.comp ht)
  unfold read
  split
  · exact hc.sub (continuous_apply _)
  exact (continuous_apply _).sub hc

theorem rd_odd {g : ℝ → ℝ → Values} (h : ∀ x y, g (-x) (-y) = -g x y)
    (i : Index) (x : Vec) : read g i (-x) = -read g i x := by
  simp only [read,Pi.neg_apply,h]; split <;> ring

theorem right_cont (i : Index) : Continuous (atV (row i)) := by
  unfold atV
  fun_prop

theorem right_odd (i : Index) (x : Vec) : atV (row i) (-x) = -atV (row i) x := by
  simp only [atV,Pi.neg_apply]
  ring

end Katznelson.Eleven.Charts
end
