module
public import Revision.Within

/-! Iterating nested open requirements, with the next closure in the previous open set. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


open NilBohr.Alweiss

def Model.Improves (A A' : Model) (L : Finset C(Ω,ℝ)) (j : ℕ) (ε : ℝ) :=
  ∃ D : Set ℕ, D.Finite ∧ D.Nonempty ∧ (∀ d ∈ D, j < d) ∧ HitsAt D (j+1) ε ∧
    closure A'.U ⊆ zone A L ε A'.q D

theorem improve (A : Model) (L : Finset C(Ω,ℝ)) (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ A', A.Improves A' L j ε := by
  classical
  obtain ⟨γ,hg,hs,ht⟩ := Model.next_bound A L he
  obtain ⟨δ,hd,hδ⟩ := exists_between (lt_min hg he)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ
  obtain ⟨W⟩ := lemma19_2 A.large one_pos j j he hd (L.image A.view)
  let f (z : Spin) := A.paint (raw W z)
  have hc : Continuous f := A.paint_cont.comp (continuous_pi fun i =>
    W.cont.comp ((continuous_apply _).comp (run_cont W.p)))
  have hy : Set.range f ⊆ zone A L ε W.p W.D := by
    rintro _ ⟨z,rfl⟩
    exact zone_ok W h₂ (fun F hF => mem_image_of_mem _ hF)
      (fun x hx => hs x (fun i => (hx i).trans h₁.le))
      (fun x y h => ht x y (by linarith)) z
  obtain ⟨V,hV,hv,hv'⟩ := normal_exists_closure_subset
    (isCompact_range hc).isClosed (zone_open A L _ W.finite) hy
  exact ⟨⟨W.p,A.large.trans W.more.le,A.p.comp ⟨W.P,W.cont⟩,V,hV,
    fun z => hv ⟨z,rfl⟩⟩,W.D,W.finite,W.nonempty,fun d h => (W.legal d h).1,
    W.hits,hv'⟩

def sample (j : ℕ) : Finset C(Ω,ℝ) := by
  classical
  exact (Finset.range (j+1)).image tests

theorem in_sample {i j : ℕ} (hi : i ≤ j) : tests i ∈ sample j := by
  classical
  exact Finset.mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi))

def err (j : ℕ) : ℝ := (1/2:ℝ)^j
theorem err_pos (j : ℕ) : 0 < err j := by unfold err; positivity
theorem err_small : Tendsto err atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem sequence : ∃ A : ℕ → Model, A 0 = initial ∧
    ∀ j, (A j).Improves (A (j+1)) (sample j) j (err j) := by
  choose f h using fun j (a : Model) => improve a (sample j) j (err_pos j)
  let A : ℕ → Model := Nat.rec initial (fun j a => f j a)
  exact ⟨A,rfl,fun j => h j (A j)⟩

end Katznelson.ZeroCase
end
