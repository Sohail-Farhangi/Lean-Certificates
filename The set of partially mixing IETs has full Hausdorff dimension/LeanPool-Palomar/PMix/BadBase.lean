module

public import PMix.FailureCount
public import PMix.DenseColumn

/-! # Comparing a large-time error with every height of an earlier stage -/
@[expose] public section
noncomputable section
open PMix.Rauzy PMix.Wedge PMix.Window PMix.Cuts MeasureTheory Finset
open scoped Classical
namespace PMix.Reversal.Stage

variable {n : ℕ} {x g : Row (n+2)} {σ : ℝ} (U : Stage x g σ)

def slice (i : Fin (n+2)) (u : ℕ) :=
  if u < (itinerary U.word i).length then U.floorSet i u else ∅

theorem slice_upper (hx : Normalized x) (i : Fin (n+2)) (u : ℕ) :
    μ.real (U.slice i u) ≤ U.width i := by
  unfold slice
  split
  · exact (U.mass hx ‹_›).le
  rw [measureReal_empty]
  exact (U.positive i).le

theorem sliced (hx : Normalized x) {E : Set ℝ} (s : Finset ℕ)
    (h : ∀ i u, u < (itinerary U.word i).length → ∀ y ∈ U.floorSet i u,
      y ∈ E → u ∈ s) :
    μ.real E ≤ s.card * total U.width := by
  let S := fun i ↦ ⋃ u ∈ s, U.slice i u
  have he : E ≤ᵐ[μ] ⋃ i ∈ univ, S i := by
    filter_upwards [show ∀ᵐ y ∂μ, y ∈ Set.Ico (0:ℝ) 1 from ae_restrict_mem measurableSet_Ico]
      with y hy
    intro hm
    have ht : y ∈ base x := by rwa [base,hx.2]
    obtain ⟨i,u,hu,he⟩ := U.path.reach (even_valid _) U.cut ht
    refine Set.mem_iUnion₂.mpr ⟨i,mem_univ _,Set.mem_iUnion₂.mpr
      ⟨u,h i u hu y he hm,?_⟩⟩
    rwa [slice,ite_eq_left hu]
  apply (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae he)).trans
  apply (measureReal_biUnion_finset_le univ S).trans
  change _ ≤ (s.card:ℝ) * ∑ i, U.width i
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ (measureReal_biUnion_finset_le s (U.slice i)).trans ?_
  simpa using sum_le_sum (s:=s) fun u _ ↦ U.slice_upper hx i u

abbrev time (i : Fin (n+2)) := (itinerary U.word i).length

theorem transfer (hx : Normalized x) {f : ℝ → ℝ} {q : ℕ}
    (hc : Cuts.Clock (reversal (n+1)) U.width U.time (exchange (evenOrder n) x) f)
    (hf : FreeCuts (reversal (n+1)) U.width)
    (hs : ∀ i j, U.time i + U.time j ≤ q) (J : Fin (n+2)) :
    μ.real (failAt (exchange (evenOrder n) x) f (U.time J)) ≤
      2 * ((Cuts.Clock.bad (reversal (n+1)) U.width U.time (exchange (evenOrder n) x) f q).card:ℝ) * total U.width := by
  let S := Cuts.Clock.bad (reversal (n+1)) U.width U.time (exchange (evenOrder n) x) f q
  let V := S ∪ S.image (fun a ↦ a - U.time J)
  have hh : (V.card:ℝ) ≤ 2 * (S.card:ℝ) := by
    have hb : V.card ≤ S.card + S.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    rw [two_mul]
    exact_mod_cast hb
  refine (U.sliced hx V ?_).trans (mul_le_mul_of_nonneg_right hh
    (sum_nonneg fun i _ ↦ (U.positive i).le))
  rintro i u hu _ ⟨t,ht,rfl⟩ hy
  rw [even_iet] at hy
  have hr := U.path.valid (even_valid _)
  have ht' := piece_subset_base hr.1 (fun j ↦ (hr.2.2 j).1) U.positive i ht
  have he := hc.error_point hf ht' J ((Nat.add_lt_add_right hu _).trans_le (hs i J)) hy
  exact mem_union.mpr (he.imp_right fun hh ↦ mem_image.mpr ⟨_,hh,Nat.add_sub_cancel _ _⟩)

end PMix.Reversal.Stage
