module

public import PMix.TupleBounds

/-! # The scalar counting conclusion from the normalized Subspace Theorem -/
@[expose] public section
noncomputable section
open NumberField Height Finset Filter PMix.Rounding
open scoped Classical
namespace PMix.Arithmetic.PlaceData

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
  {d : ℕ} {D : Matrix (Fin d) (Fin d) ℤ} {l a b : ℝ}
  {v : Fin d → K} {β : K} {Q : ℕ}
  (P : PlaceData D v β l) (s : Separated v β l a b Q)

theorem one_coordinate (hs : s.h = 0) (n : ℕ) :
    1 ≤ archProduct (P.forms s.c) (pt s n) := by
  have hn : IsEmpty (Fin s.h) := by rw [hs]; infer_instance
  have he := s.eqn n
  rw [sum_of_isEmpty, add_zero] at he
  rw [P.point_product]
  have H := arch_integral_one_le (traceVal_ne_zero P.inj P.nonzero (s.nz n))
    (isIntegral_traceVal P.iv P.iu _ _ _)
  refine H.trans_eq (prod_congr rfl ?_)
  intro w _
  rw [place_eq_abs]
  split
  · rw [he]
  · rfl

theorem impossible (H : NormalizedSubspace K) {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ᶠ n in atTop, archProduct (P.forms s.c) (pt s n) <
      enlarged (pt s n) ^ (-ε)) : False := by
  by_cases h : s.h = 0
  · obtain ⟨n,hn⟩ := hs.exists
    have hm := enlarged_ge_one (pt s n)
    have hle := Real.rpow_le_rpow_of_nonpos zero_lt_one hm (neg_nonpos.mpr hε.le)
    rw [Real.one_rpow] at hle
    exact (not_lt_of_ge (P.one_coordinate s h n)) (hn.trans_le hle)
  obtain ⟨T,hT,hsmall⟩ := integral_subspace H (show 2 ≤ s.h+1 by omega)
    (P.forms s.c) (P.forms_independent s.c) hε
  have hy (n : ℕ) := traceVal_ne_zero P.inj P.nonzero (s.nz n)
  have havoid := trace_escape_finite_submodules P.σ P.left P.right P.hl P.escape
    (.of_forall hy) s.first s.gaps T.finite_toSet hT
  obtain ⟨n,hn,hnot⟩ := (hs.and havoid).exists
  obtain ⟨V,hV,hmem⟩ := hsmall (pt s n) (powerTuple_ne_zero (hy n) β _)
    (isIntegral_powerTuple (isIntegral_traceVal P.iv P.iu _ _ _) P.iu _) hn.le
  exact hnot V hV hmem

include P in
theorem uniform (H : NormalizedSubspace K) (hd : 0 < d) (ha : 0 < a) (b : ℝ) :
    UniformCount D l a b := by
  have hg : 1 ≤ growth β := one_le_prod₀ (fun _ _ ↦ le_max_left _ _)
  have hc : 1 ≤ cost v l b := one_le_prod₀ (fun _ _ ↦ one_le_traceFactor ..)
  obtain ⟨Q,hQ,ε,hε,hsmall⟩ := exponential_gap hg P.hb
  apply uniformCount_of_no_sparse hd P.left P.hl P.right P.nonzero ha hQ
  intro hf
  obtain ⟨s⟩ := hf.separated
  apply P.impossible s H hε
  filter_upwards [s.grows.eventually (hsmall _ hc)] with n hn
  have hm := zero_lt_one.trans_le (enlarged_ge_one (pt s n))
  exact ((P.prod_est s n).trans_lt hn).trans_le
    (Real.rpow_le_rpow_of_nonpos hm (P.height_est s hQ n) (neg_nonpos.mpr hε.le))

include P in
/-- A single positive threshold works simultaneously on all compact annuli.
The input H is still required; it is not an axiom in this development. -/
theorem scalar (H : NormalizedSubspace K) (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ ∀ a b : ℝ, 0 < a → ScalarSuperLog l a b η := by
  refine ⟨threshold D, threshold_pos D, ?_⟩
  intro a b ha A hA
  obtain ⟨N,hN⟩ := P.uniform H hd ha b A hA
  exact ⟨N, fun n hn u hu hu' ↦ hN n hn ⟨u,hu,hu'⟩⟩

end PMix.Arithmetic.PlaceData
