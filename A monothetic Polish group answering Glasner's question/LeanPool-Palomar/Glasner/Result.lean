module
public import Glasner.Hull
public import Glasner.Convergence

/-! The simultaneous limits kill every character of the monothetic Polish group.
Nothing here assumes the existence of a solution to a recurrence problem. -/
@[expose] public section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation Set Filter Topology TopologicalSpace

namespace Ladder
variable (C : Ladder)

abbrev G := hull (C.system.homeo 1)
abbrev t : C.G := gen (C.system.homeo 1)

theorem simultaneous (α : Torus) :
    ∃ u : ℕ → ℤ, Tendsto (fun k => C.t ^ u k) atTop (𝓝 C.t) ∧
      Tendsto (fun k => u k • α) atTop (𝓝 0) := by
  have ht (k : ℕ) : ∃ n ∈ (C.E k).S, ‖n • α‖ < C.r k := by
    obtain ⟨n,hn,hb⟩ := (C.E k).test (fun _ => α)
    exact ⟨n,hn,hb 0⟩
  choose u hu hs using ht
  refine ⟨u,?_,?_⟩
  · apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => C.system.homeo 1 ^ u n) atTop (𝓝 (C.system.homeo 1))
    simp_rw [powers]
    exact C.converge hu
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds C.small
    (fun _ => dist_nonneg) (fun i => by simpa using (hs i).le)

theorem no_characters (χ : C.G →* Circle) (hc : Continuous χ) : χ = 1 := by
  obtain ⟨α,hα⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective (χ C.t)
  rw [AddCircle.homeomorphCircle_apply] at hα
  obtain ⟨u,hu,hs⟩ := C.simultaneous α
  have h1 : Tendsto (fun n => χ (C.t ^ u n)) atTop (𝓝 (χ C.t)) :=
    (hc.tendsto C.t).comp hu
  have h2 : Tendsto (fun n => χ (C.t ^ u n)) atTop (𝓝 1) := by
    simp_rw [map_zpow,← hα,← AddCircle.toCircle_zsmul]
    simpa [Function.comp_def] using (AddCircle.continuous_toCircle.tendsto (0 : Torus)).comp hs
  have hχ : χ C.t = 1 := tendsto_nhds_unique h1 h2
  have hd : DenseRange (fun n : ℤ => C.t ^ n) := dense_powers _
  have he : (fun g => χ g) = (fun _ => (1 : Circle)) := by
    apply hd.equalizer hc continuous_const
    funext n
    simp [hχ]
  exact MonoidHom.ext fun g => congrFun he g

def act (g : C.G) (x : C.omegaSpace) := g.val x

theorem act_cont : Continuous (Function.uncurry C.act) :=
  eval_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

end Ladder

/-- Glasner's group. The action is exhibited by a jointly continuous function
satisfying both action laws. Its topological generator has no fixed point. -/
theorem glasner :
    ∃ (G : Type) (_ : TopologicalSpace G) (_ : Group G), IsTopologicalGroup G ∧
      PolishSpace G ∧ (∀ x y : G, x*y = y*x) ∧
      (∀ χ : G →* Circle, Continuous χ → χ = 1) ∧
      ∃ g : G, DenseRange (fun n : ℤ => g ^ n) ∧
        ∃ (X : Type) (_ : TopologicalSpace X), Nonempty X ∧ CompactSpace X ∧
          MetrizableSpace X ∧ ∃ a : G → X → X, Continuous (Function.uncurry a) ∧
            (∀ x, a 1 x = x) ∧ (∀ h k x, a (h*k) x = a h (a k x)) ∧
            ∀ x, a g x ≠ x := by
  obtain ⟨C⟩ := ladder
  exact ⟨C.G,inferInstance,inferInstance,inferInstance,hull_polish _,hull_comm _,
    C.no_characters,C.t,dense_powers _,C.omegaSpace,inferInstance,inferInstance,
    inferInstance,inferInstance,C.act,C.act_cont,fun _ => rfl,fun _ _ _ => rfl,C.free⟩

end Katznelson.Glasner
end
