module

public import PMix.Family
public import PMix.Truncate
public import PMix.TerminalFactor

/-! # Grouping and selecting actual projective branches -/
@[expose] public section
noncomputable section
open PMix.SectionMap MeasureTheory Set
open scoped ENNReal
namespace PMix.Tree.Branches

variable {I J : Type*} {k : ℕ} {S : Branches I (Fin k → ℝ)}
  {T : Branches J (Fin k → ℝ)}
  {A : I → Matrix (Fin k) (Fin k) ℝ} {δ c : ℝ}

theorem LinearBranches.grouped (H : S.LinearBranches A δ)
    (f : J → List I) (hb : T.base = S.base)
    (hf : ∀ j, T.branch j = S.act (f j)) :
    T.LinearBranches (fun j ↦ wordMatrix A (f j)) δ := by
  refine ⟨H.positive, by rw [hb]; exact H.compact, ?_, ?_, ?_, fun j ↦ H.cols_word _⟩
  · rw [hb]; exact H.simple
  · rw [hb]; exact H.inside
  · intro j
    rw [hf,hb]
    exact fun _ hx ↦ H.act_eq_closed _ hx

variable {N : ℕ} {hN : 0 < N}
  {F : Finset {w : List I // w.length = N}}

variable (L : (S.blocks N hN).Selection (coneNormal S.base) F)

abbrev Selection.system (L : (S.blocks N hN).Selection (coneNormal S.base) F) :=
  (S.blocks N hN).relabel L.label

theorem Selection.linear (H : S.LinearBranches A δ) :
    L.system.LinearBranches (fun j ↦ wordMatrix A (L.label j).val) δ :=
  H.grouped (fun j ↦ (L.label j).val) rfl (fun _ ↦ rfl)

theorem Selection.shrink (H : S.UniformRows A c δ) :
    L.system.Shrinks (δ⁻¹ * δ⁻¹) (-Real.log (1-c) * N) :=
  H.grouped (fun j ↦ (L.label j).val) rfl (fun _ ↦ rfl) (fun j ↦ (L.label j).property)

theorem Selection.covered :
    1/2 ≤ L.system.Z (coneNormal L.system.base) := L.coverage

end PMix.Tree.Branches

namespace PMix.Tree.Branches

variable {I : Type} {n : ℕ} {S : Branches I (Fin (n+2) → ℝ)}
  {A : I → Matrix (Fin (n+2)) (Fin (n+2)) ℝ} {δ c : ℝ}
  {N : ℕ} {hN : 0 < N} {F : Finset {w : List I // w.length = N}}
  (L : (S.blocks N hN).Selection (coneNormal S.base) F)
  (H : S.LinearBranches A δ) (G : S.UniformRows A c δ)
  (hu : 0 < coneVolume (n+2) S.base)

def Selection.family (p : Fin L.m)
    (M : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) (hM : IsUnit M)
    (hc : ∀ j, 0 < ∑ i, M i j) (hn : ∀ x ∈ S.base, PMix.Normalized (project M x)) :
    PMix.Family n L.m := by
  let W := L.linear H
  have hδ : δ ≤ 1 := by
    obtain ⟨x,hx⟩ := S.nonempty
    exact (H.inside x hx 0).trans (simplex_le (H.simple hx) 0)
  let M₁ := wordMatrix (fun j ↦ wordMatrix A (L.label j).val) [p]
  let law := W.law hu L.covered p hδ (le_max_left 1 (entries M₁))
    (fun x hx ↦ (mass_le_entries (W.cols_word [p]).col (H.simple hx)).trans (le_max_right _ _))
  have hd := H.positive
  exact ⟨L.system, _, δ, W, hu, law, δ⁻¹ * δ⁻¹, -Real.log (1-c) * N, by positivity,
    mul_pos G.rate (Nat.cast_pos.mpr hN), L.shrink G, M, hM, hc, hn⟩

end PMix.Tree.Branches
