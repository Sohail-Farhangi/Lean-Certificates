module
public import Revision.XIRaise

/-! Make every pair vanish to a prescribed order by finitely many affine operations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

variable [Fintype I]
theorem keep_factor (u : Mix g) (H : M I) (hh : ∀ f, Allowed g f → H ∣ plug f H)
    (hp : H ∣ p) : H ∣ u.effect w p := by
  induction u with
  | single f hf => exact dvd_mul_of_dvd_right ((hh f hf).trans (map_dvd _ hp)) _
  | join s a b c ha hb hc =>
    change H ∣ a.effect w p + s • (b.effect w p - c.effect w p)
    rw [Algebra.smul_def]
    exact dvd_add ha (dvd_mul_of_dvd_right (dvd_sub hb hc) _)

variable [DecidableEq I]
theorem raise_all (hg : g ≠ 0) (h : Regular g w m p)
    (ih : ∀ i : I, Nonempty (Rest i) → Solves g (Rest i)) (D : Finset (I × I)) (k : ℕ) :
    ∃ u : Mix g, ∀ a ∈ D, a.1 ≠ a.2 → wall a.1 a.2 ^ k ∣ u.effect w p := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨Mix.unit _,by simp⟩
  | @insert a D _ hD =>
    obtain ⟨v,hv⟩ := hD
    by_cases ha : a.1 = a.2
    · refine ⟨v,?_⟩
      intro b hb hne
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact (hne ha).elim
      exact hv b hb hne
    obtain ⟨z,hz⟩ : ∃ z : Mix g, wall a.1 a.2 ^ k ∣ z.effect w (v.effect w p) := by
      clear hv
      induction k with
      | zero => exact ⟨.unit _,by simp⟩
      | succ k hk =>
        obtain ⟨u,hu⟩ := hk
        obtain ⟨t,ht⟩ := raise_once hg ⟨a.2,Ne.symm ha⟩ (ih a.1 ⟨⟨a.2,Ne.symm ha⟩⟩) ((h.stable v).stable u) hu
        exact ⟨t.after u,by rw [Mix.combine]; exact ht⟩
    refine ⟨z.after v,?_⟩
    rw [Mix.combine]
    intro b hb hne
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact hz
    apply keep_factor z _ _ (hv b hb hne)
    intro f _
    rw [map_pow]
    exact pow_dvd_pow_of_dvd (wall_preserve f _ _) _


end Katznelson.Substitutions
end
