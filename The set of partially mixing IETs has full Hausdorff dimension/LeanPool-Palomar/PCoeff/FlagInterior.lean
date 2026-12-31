module

public import PCoeff.CentralFlags
public import PCoeff.FlagLinear

/-! # The weak cone has nonempty interior -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


def definite (p : Rows (Fin k)) (x : Fin k → ℝ) (a b : Fin k) :=
  (∀ i, i ≠ a → 0 < up p x i) ∧ (∀ i, i ≠ b → 0 < dn p x i)

theorem inside_of_definite {a b : Fin k} {v w : List (Fin k)}
    (hu : p.top = a::v) (hv : p.bottom = b::w) (hx : definite p x a b) :
    x ∈ interior (cone p) := by
  have ht : ∀ᶠ y in 𝓝 x, ∀ i, 0 ≤ up p y i := by
    refine eventually_all.mpr fun i ↦ ?_
    by_cases h : i = a
    · subst i
      exact Eventually.of_forall fun y ↦ by simp [up,hu,position]
    exact ((readFlag p.top i).continuous_of_finiteDimensional.continuousAt.eventually
      (lt_mem_nhds (hx.1 i h))).mono fun _ ha ↦ le_of_lt ha
  have hb : ∀ᶠ y in 𝓝 x, ∀ i, 0 ≤ dn p y i := by
    refine eventually_all.mpr fun i ↦ ?_
    by_cases h : i = b
    · subst i
      exact Eventually.of_forall fun y ↦ by simp [dn,hv,position]
    have hi : readFlag p.bottom i x < 0 := neg_pos.mp (hx.2 i h)
    exact ((readFlag p.bottom i).continuous_of_finiteDimensional.continuousAt.eventually
      (gt_mem_nhds hi)).mono fun _ ha ↦ neg_nonneg.mpr (le_of_lt ha)
  exact mem_interior_iff_mem_nhds.mpr (ht.and hb)

theorem Standard.interior_point (h : Standard p) : (interior (cone p)).Nonempty := by
  obtain ⟨hp,a,b,u,v,he,ht,hb⟩ := h
  refine ⟨centre a b,inside_of_definite ht hb ⟨?_,?_⟩⟩
  · intro i hi
    have hm := (hp.2.2 i).1
    have hn := hp.1
    rw [ht] at hm hn
    rw [up,ht,off_head hn hm hi (fun j h₁ h₂ ↦ by simp [centre,h₁,h₂])]
    simp [centre]
  intro i hi
  have hm := (hp.2.2 i).2
  have hn := hp.2.1
  rw [hb] at hm hn
  rw [dn,hb,off_head hn hm hi (fun j h₁ h₂ ↦ by simp [centre,h₁,h₂])]
  simp [centre,he.symm]

end Suspend

end PMix.Fixed
