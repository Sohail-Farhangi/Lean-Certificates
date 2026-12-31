module

public import PMix.RawCover
public import PMix.ConeNormal

/-! # Loop recurrence for normalized cone volume -/
@[expose] public section
noncomputable section
open PMix.SectionMap MeasureTheory Set Matrix
open scoped Matrix
namespace PMix.Rauzy

variable {k : ℕ} {N : ℕ} {x : Fin k → ℝ}
  {p r : Rows (Fin k)} {W l : List (Arrow (Fin k))} {t : ℝ}

theorem raw_smul (hx : x ∈ raw l) (ht : 0 < t) : t • x ∈ raw l := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨t • y,fun i ↦ mul_pos ht (hy i),Matrix.mulVec_smul _ _ _⟩

theorem seen_smul (hx : x ∈ seen r W p) (ht : 0 < t) : t • x ∈ seen r W p := by
  obtain ⟨v,hw,hx⟩ := mem_seen.mp hx
  exact mem_seen.mpr ⟨v,hw,raw_smul hx ht⟩

variable [NeZero k]

theorem Arena.normal_null (H : Arena r N) (h : Walk r W r) (hp : Reach r p) :
    coneVolume k (raw [] \ seen r W p) = 0 := by
  have ho := (Walk.nil r).raw_open
  rw [coneVolume_apply (ho.measurableSet.diff (h.seen_open p).measurableSet)]
  refine measure_mono_null ?_ (H.full_raw h hp (tall_one k))
  rintro x ⟨⟨hx,hn⟩,hc⟩
  refine ⟨(cap_one x).mpr ⟨?_,hc.2.2⟩,fun hx' ↦ hn (seen_smul hx' (inv_pos.mpr hc.2.1))⟩
  have ha : (∑ i, x i) • normalize x ∈ raw [] := raw_smul hx hc.2.1
  rw [rep_cone hc] at ha
  exact (raw_nil _).mp ha

theorem Arena.normal_cover (H : Arena r N) (h : Walk r W r)
    {u v : Set (Fin k → ℝ)} (hu : u ⊆ raw []) (hv : u ∩ seen r W r ⊆ v) :
    u ≤ᵐ[coneNormal u] v := by
  change ∀ᵐ x ∂coneNormal u, x ∈ u → x ∈ v
  rw [ae_iff,coneNormal,Measure.smul_apply,smul_eq_mul]
  have hn : {x | ¬ (x ∈ u → x ∈ v)} ⊆ raw [] \ seen r W r := by
    intro x hx
    have hux : x ∈ u := by
      by_contra hh
      exact hx (fun ha ↦ (hh ha).elim)
    exact ⟨hu hux,fun hs ↦ hx (fun _ ↦ hv ⟨hux,hs⟩)⟩
  rw [measure_mono_null hn (H.normal_null h (reach_self _)),mul_zero]

end PMix.Rauzy
