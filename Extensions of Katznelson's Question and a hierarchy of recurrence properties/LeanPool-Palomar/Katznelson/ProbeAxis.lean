module
public import Katznelson.BiasScale
public import Katznelson.Fresh

/-! A single real projection detects a quarter of the coordinates, without any continuous random variables. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

abbrev Point (m : ℕ) := Fin (4*m)

theorem choose_axis {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ∃ d : Dir, 1/2 ≤ (z * direction d).re := by
  have hp : 0 < ‖z‖ := by linarith
  have hu : ‖z/(‖z‖:ℂ)‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne']
  obtain ⟨d,hd⟩ := favorable _ hu
  refine ⟨d,?_⟩
  rw [div_mul_eq_mul_div,Complex.div_ofReal_re,le_div_iff₀ hp] at hd
  linarith

theorem many {m : ℕ} (f : Point m → Dir) :
    ∃ d : Dir, ∃ e : Fin m ↪ Point m, ∀ i, f (e i) = d := by
  let A (d : Dir) := univ.filter fun i => f i = d
  have ex : ∃ d, m ≤ (A d).card := by
    by_contra! hh
    have hc := sum_lt_sum_of_nonempty univ_nonempty (fun d _ => hh d)
    have ht : (univ : Finset (Point m)).card = ∑ d, (A d).card :=
      card_eq_sum_card_fiberwise (f:=f) (fun _ _ => mem_univ _)
    rw [← ht,sum_const,card_univ,card_univ,nsmul_eq_mul,Fintype.card_fin] at hc
    norm_num [Dir] at hc
  obtain ⟨d,hd⟩ := ex
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (A d) by simpa only [Fintype.card_fin,
      Fintype.card_coe] using hd)
  exact ⟨d,⟨fun i => (e i).val,fun i j h => e.injective (Subtype.ext h)⟩,
    fun i => (mem_filter.mp (e i).property).2⟩

theorem good_row {m : ℕ} (z : Point m → ℂ) (h : ∀ j, 1 ≤ ‖z j‖) :
    ∃ d : Dir, ∃ e : Fin m ↪ Point m, ∀ i, 1/2 ≤ (z (e i) * direction d).re := by
  choose f hf using fun j => choose_axis (h j)
  obtain ⟨d,e,he⟩ := many f
  exact ⟨d,e,fun i => by rw [← he i]; exact hf _⟩

end Katznelson.Probes
end
