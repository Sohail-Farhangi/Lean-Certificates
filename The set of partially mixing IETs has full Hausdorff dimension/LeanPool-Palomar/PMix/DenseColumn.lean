module

public import PMix.InvariantCell
public import PMix.Chain

/-! # Uniform distribution of a positive invariant set at the preceding scale -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Tree MeasureTheory Set Filter
open scoped Matrix
namespace PMix.Reversal.Stage

variable {n : ℕ} {h g x : Row (n+2)} {δ σ C : ℝ}
  (U : Stage x h σ) (V : Stage x g σ) {S : Set ℝ}

theorem floor_meas {i k} (hk : k < (itinerary U.word i).length) :
    MeasurableSet (U.floorSet i k) := by
  obtain ⟨a,ha⟩ := U.path.level_interval (even_valid _) U.cut hk
  rw [floorSet,ha]
  exact measurableSet_Ico

theorem floor_invariant (hx : Normalized x)
    (hm : MeasurableSet S) (hi : exchange (evenOrder n) x ⁻¹' S = S)
    {i k} (hk : k < (itinerary U.word i).length) :
    μ.real (U.floorSet i 0 ∩ S) = μ.real (U.floorSet i k ∩ S) := by
  have h₀ := itinerary_pos U.word i
  refine invariant_cell (exchange_preserves _ hx) hm hi k (U.floor_meas h₀)
    (U.floor_meas hk) ?_ ((U.mass hx h₀).trans (U.mass hx hk).symm)
  rw [floorSet,level_zero,← even_iet]
  exact mapsTo_image _ _

theorem dense_column (hx : Normalized x) (hm : MeasurableSet S)
    (hi : exchange (evenOrder n) x ⁻¹' S = S) (hS : 0 < μ.real S) :
    ∃ j, ∀ m < (itinerary U.word j).length,
      (μ.real S / 2) * U.width j ≤ μ.real (U.floorSet j m ∩ S) := by
  let P := U.tiles (c := 1) hx univ (fun i k hk ↦ by
    rw [one_mul,inter_univ,U.mass hx hk])
  obtain ⟨a,ha⟩ := P.some_dense hS
  change U.Floors at a
  change (μ.real S / 2) * μ.real (U.floorSet a.1 a.2) ≤
    μ.real (U.floorSet a.1 a.2 ∩ S) at ha
  rw [U.mass hx a.2.isLt,← U.floor_invariant hx hm hi a.2.isLt] at ha
  refine ⟨a.1,?_⟩
  intro m hm'
  rw [← U.floor_invariant hx hm hi hm']
  exact ha

theorem invariant_tiles (hx : Normalized x) (hd : Direction δ h) (hg : Direction δ g)
    (hδ : 0 < δ) (hs : 0 < σ) (hC : 0 < C) (hup : total g ≤ C * total h)
    (hf : U.Refines V) (hm : MeasurableSet S) (hi : exchange (evenOrder n) x ⁻¹' S = S)
    (hS : 0 < μ.real S) :
    Nonempty (Tiles S (μ.real S / 2 * (δ * σ / C)) (total U.width)) := by
  obtain ⟨j,hj⟩ := V.dense_column hx hm hi hS
  refine ⟨U.tiles hx S ?_⟩
  intro i k hk
  obtain ⟨m,hm',hl⟩ := U.has_piece V hf i j k hk
  rw [mul_assoc]
  apply le_trans _ ((hj m hm').trans (measureReal_mono (inter_subset_inter hl (Subset.refl _))))
  exact mul_le_mul_of_nonneg_left (U.inside_size V hx hd hg hδ hs hC hup i j) (by positivity)

end PMix.Reversal.Stage
