module
public import Revision.XDKLong
public import Revision.XDKLower
public import Revision.XDKFilter

/-! The positive assertion of Frantzikinakis–Lesigne–Wierdl, Theorem 1.4, for every power band in §1.4. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

open Lifting Polynomial

theorem measurable (s : ℕ) {α : ℝ} (ha : Irrational α) (Z : Process) {A : Set Z.Y}
    (hA : Z.Pos A) :
    ∃ n ∈ band (s+1) α, 0 < Z.μ {x | ∀ i ≤ s, Z.R ((i:ℤ)*n) x ∈ A} := by
  obtain ⟨L,δ,hd,hu⟩ := multiples Z s hA
  let f (n : ℤ) := Z.μ.real (hits Z s (fun _ => A) n)
  have hf (n : ℤ) : 0 ≤ f n := measureReal_nonneg
  have hg (n : ℤ) : f n ≤ 1 := by simp [f]
  have hb : Bnd f := ⟨1,fun n => by rw [abs_of_nonneg (hf n)]; exact hg n⟩
  have hw (b : ℝ) : Bnd (weighted f s b) := weight_bound f hf hg b (X^(s+1))
  have hp := positive hb hf hd hu
  by_contra h
  have hn : ∀ n ∈ band (s+1) α, f n = 0 := by
    intro n hn
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    exact nonpos_iff_eq_zero.mp (le_of_not_gt (fun ht => h ⟨n,hn,ht⟩))
  have h2 : Irrational (α+α) := by
    simpa [two_mul] using ha.intCast_mul (by norm_num : (2:ℤ) ≠ 0)
  have hc := compare L (hb.add (hw (α+α))) ((hw α).scale 2) (no_band hf hn)
  have ht (b : ℝ) (hir : Irrational b) : (law (initial L)).E (weighted f s b) = 0 :=
    two_modes Z s A hA.1 _ hir
  rw [(law _).add hb (hw _),(law _).scale (hw _),ht _ h2,ht _ ha,add_zero,mul_zero] at hc
  exact hp.not_ge hc

end Katznelson.Steps.Bands
end
