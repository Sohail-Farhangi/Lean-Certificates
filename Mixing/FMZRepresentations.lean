module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Algebra.Semigroup
public import Mixing.FMZSystems

@[expose] public section

/-! ## Mixing.StrongMixing -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # Strong mixing and its spectral disjointness criterion -/

section

open Filter Set
open scoped Mixing Topology

namespace Mixing

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- The free ultrafilters, written `G*` in the paper. -/
def freeUltrafilters (G : Type*) : Set (Ultrafilter G) := {p | (p : Filter G) ≤ cofinite}

/-- The weak coefficients converge to zero along every sequence escaping finite sets. -/
def IsStronglyMixing : Prop :=
  ∀ g : ℕ → G, Tendsto g atTop cofinite → ∀ x y : H,
    Tendsto (fun n => inner ℂ x (U (g n) y)) atTop (𝓝 0)

/-- Testing a cofinite limit on sequences escaping finite sets. -/
theorem tendsto_cofinite_iff_forall_escaping_sequences {G X : Type*} [TopologicalSpace X]
    (f : G → X) (x : X) :
    Tendsto f cofinite (𝓝 x) ↔ ∀ g : ℕ → G, Tendsto g atTop cofinite →
      Tendsto (f ∘ g) atTop (𝓝 x) := by
  constructor
  · intro h g hg
    exact h.comp hg
  · intro h
    by_contra hn
    obtain ⟨S, hS, hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
    have hInf : {g | f g ∉ S}.Infinite := frequently_cofinite_iff_infinite.mp hbad
    let e := Set.Infinite.natEmbedding _ hInf
    let g : ℕ → G := fun n => (e n : G)
    have hg : Function.Injective g := Subtype.val_injective.comp e.injective
    have hlim := h g (Nat.cofinite_eq_atTop ▸ hg.tendsto_cofinite)
    have hEv : ∀ᶠ n in atTop, f (g n) ∈ S := hlim.eventually hS
    obtain ⟨n, hn⟩ := hEv.exists
    exact (e n).property hn

theorem isStronglyMixing_iff_isUMixing_free :
    IsStronglyMixing U ↔ IsUMixing U (freeUltrafilters G) := by
  constructor
  · intro h p hp
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    have hC := (tendsto_cofinite_iff_forall_escaping_sequences
      (fun g => inner ℂ x (U g y)) 0).mpr fun g hg => h g hg x y
    simpa only [zero_apply, inner_zero_right] using
      tendsto_nhds_unique (tendsto_ultrafilterOperator_coeff U p x y) (hC.mono_left hp)
  · intro h g hg x y
    have hC : Tendsto (fun a => inner ℂ x (U a y)) cofinite (𝓝 0) := by
      apply (Filter.tendsto_iff_ultrafilter _ _ _).mpr
      intro p hp
      have hlim := tendsto_ultrafilterOperator_coeff U p x y
      rw [h p hp, zero_apply, inner_zero_right] at hlim
      exact hlim
    exact hC.comp hg

/-- The iterates `Δ^n` in Proposition 6(i). -/
def ultrafilterDeltaIterate (P : Set (Ultrafilter G)) : ℕ → Set (Ultrafilter G)
  | 0 => P
  | n + 1 => ultrafilterDelta (ultrafilterDeltaIterate P n)

/-- Proposition 6(i), strong mixing can be tested using any iterate of Δ. -/
theorem isStronglyMixing_iff_isUMixing_deltaIterate (n : ℕ) :
    IsStronglyMixing U ↔ IsUMixing U (ultrafilterDeltaIterate (freeUltrafilters G) n) := by
  induction n with
  | zero => exact isStronglyMixing_iff_isUMixing_free U
  | succ n ih => exact ih.trans (isUMixing_iff_ultrafilterDelta U _)

variable [IsMulCommutative G]

/-- Proposition 6(ii), strong mixing can be tested on products of any fixed
positive number `n+1` of free ultrafilters. -/
theorem isStronglyMixing_iff_isUMixing_freeProducts (n : ℕ) :
    IsStronglyMixing U ↔ IsUMixing U (ultrafilterProductsSucc (freeUltrafilters G) n) :=
  (isStronglyMixing_iff_isUMixing_free U).trans (isUMixing_iff_ultrafilterProductsSucc U _ n)

universe u

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable (U₁ : G →* (H₁ ≃ₗᵢ[ℂ] H₁))

/-- Corollary 5(i). Generation by the free ultrafilters is equivalent to
spectral disjointness from all strongly mixing actions. -/
theorem generated_free_iff_spectrallyDisjoint_all_stronglyMixing :
    IsUGenerated U₁ (freeUltrafilters G) ↔
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (V : G →* (K ≃ₗᵢ[ℂ] K)), IsStronglyMixing V → SpectrallyDisjoint U₁ V := by
  constructor
  · intro h K _ _ _ V hV
    have hd := (theorem3_1 U₁ (freeUltrafilters G)).2.mp h
    exact @hd K _ _ _ V ((isStronglyMixing_iff_isUMixing_free V).mp hV)
  · intro h
    apply (theorem3_1 U₁ (freeUltrafilters G)).2.mpr
    intro K _ _ _ V hV
    exact @h K _ _ _ V ((isStronglyMixing_iff_isUMixing_free V).mpr hV)

omit [IsMulCommutative G] in
/-- Corollary 5(ii). An injective ultrafilter operator is a sufficient condition
for disjointness from every action mixing along that ultrafilter. -/
theorem spectrallyDisjoint_of_ultrafilterOperator_injective {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : G →* (K ≃ₗᵢ[ℂ] K)) (p : Ultrafilter G)
    (hU : Function.Injective (ultrafilterOperator U p)) (hV : ultrafilterOperator V p = 0) :
    SpectrallyDisjoint U V := by
  intro J hJ
  apply ContinuousLinearMap.ext
  intro x
  apply hU
  rw [← hJ.ultrafilter, hV, zero_apply, map_zero, zero_apply, map_zero]

end Mixing
end

/-! ## Mixing.MildMixing -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # Rigid vectors and mild mixing -/

section

open Filter Set
open scoped InnerProductSpace Mixing Topology

namespace Mixing

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- The free idempotents `E(G*)`. -/
def freeIdempotentUltrafilters (G : Type*) [Group G] : Set (Ultrafilter G) :=
  {p | p ∈ freeUltrafilters G ∧ p * p = p}

omit [Group G] in
theorem isClosed_freeUltrafilters : IsClosed (freeUltrafilters G) := by
  have h : freeUltrafilters G = ⋂ S : {S : Set G // S ∈ (cofinite : Filter G)}, {p | S.val ∈ p} := by
    ext p
    simp only [freeUltrafilters, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
    rfl
  rw [h]
  exact isClosed_iInter fun S => ultrafilter_isClosed_basic S.val

theorem mul_mem_freeUltrafilters {p q : Ultrafilter G} (hq : q ∈ freeUltrafilters G) :
    p * q ∈ freeUltrafilters G := by
  intro S hS
  change ∀ᶠ a in ((p * q : Ultrafilter G) : Filter G), a ∈ S
  rw [Ultrafilter.eventually_mul]
  filter_upwards with a
  exact hq (((mul_right_injective a).tendsto_cofinite) hS)

/-- Weak convergence of the orbit of `x` to `x` along the displayed sequence. -/
def IsRigidAlong (g : ℕ → G) (x : H) : Prop :=
  ∀ y : H, Tendsto (fun n => ⟪y, U (g n) x⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ)

/-- A vector is rigid if its orbit returns weakly along a sequence escaping finite sets. -/
def IsRigidVector (x : H) : Prop :=
  ∃ g : ℕ → G, Tendsto g atTop cofinite ∧ IsRigidAlong U g x

/-- Mild mixing means that zero is the only rigid vector. -/
def IsMildlyMixing : Prop := ∀ x : H, IsRigidVector U x → x = 0

/-- Lemma 6. A rigid sequence yields a free idempotent ultrafilter fixing the vector. -/
theorem exists_freeIdempotent_fixed_of_rigidAlong (g : ℕ → G) (hg : Tendsto g atTop cofinite)
    (x : H) (hx : IsRigidAlong U g x) :
    ∃ p ∈ freeIdempotentUltrafilters G, ultrafilterOperator U p x = x := by
  let S : Set (Ultrafilter G) := {p | p ∈ freeUltrafilters G ∧ ultrafilterOperator U p x = x}
  have hNonempty : S.Nonempty := by
    obtain ⟨p, hp⟩ := exists_ultrafilter_le (Filter.map g atTop)
    refine ⟨p, hp.trans hg, ?_⟩
    apply ext_inner_left ℂ
    intro y
    have hlim : Tendsto (fun a : G => ⟪y, U a x⟫_ℂ) (Filter.map g atTop) (𝓝 ⟪y, x⟫_ℂ) :=
      Filter.tendsto_map'_iff.mpr (hx y)
    exact tendsto_nhds_unique (tendsto_ultrafilterOperator_coeff U p y x)
      (hlim.mono_left hp)
  have hClosed : IsClosed S := by
    have hFix : IsClosed (⋂ y : H, {p | ⟪y, ultrafilterOperator U p x⟫_ℂ = ⟪y, x⟫_ℂ}) := by
      apply isClosed_iInter
      intro y
      exact isClosed_eq
        ((ContinuousLinearMapWOT.continuous_dual_apply x (InnerProductSpace.toDual ℂ H y)).comp
          (continuous_ultrafilterOperator_wot U)) continuous_const
    have he : S = freeUltrafilters G ∩ ⋂ y : H,
        {p | ⟪y, ultrafilterOperator U p x⟫_ℂ = ⟪y, x⟫_ℂ} := by
      ext p
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact and_congr_right fun _ => ⟨fun h y => congrArg (inner ℂ y) h, ext_inner_left ℂ⟩
    rw [he]
    exact isClosed_freeUltrafilters.inter hFix
  have hMul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S := by
    rintro p ⟨_, hp⟩ q ⟨hq₁, hq₂⟩
    refine ⟨mul_mem_freeUltrafilters hq₁, ?_⟩
    rw [ultrafilterOperator_mul]
    change ultrafilterOperator U p (ultrafilterOperator U q x) = x
    rw [hq₂, hp]
  obtain ⟨p, ⟨hp, hfix⟩, hidem⟩ := exists_idempotent_in_compact_subsemigroup
    Ultrafilter.continuous_mul_left S hNonempty hClosed.isCompact hMul
  exact ⟨p, ⟨hp, hidem⟩, hfix⟩

/-- Lemma 7. A free idempotent acts as a self-adjoint idempotent. -/
theorem ultrafilterOperator_isOrthogonalProjection (p : Ultrafilter G)
    (hp : p ∈ freeIdempotentUltrafilters G) :
    ultrafilterOperator U p * ultrafilterOperator U p = ultrafilterOperator U p ∧
      IsSelfAdjoint (ultrafilterOperator U p) := by
  have hIdem : ultrafilterOperator U p * ultrafilterOperator U p = ultrafilterOperator U p := by
    rw [← ultrafilterOperator_mul, hp.2]
  exact ⟨hIdem, isSelfAdjoint_of_idempotent_contraction _ hIdem
    (ultrafilterOperator_norm_le_one U p)⟩

/-- If the weak ultrafilter limit of a vector equals the vector itself, then
the unitary orbit also converges to that vector in norm along the ultrafilter. -/
theorem tendsto_orbit_of_ultrafilter_fixed (p : Ultrafilter G) (x : H)
    (hx : ultrafilterOperator U p x = x) :
    Tendsto (fun g => U g x) (p : Filter G) (𝓝 x) := by
  have hCoeff := tendsto_ultrafilterOperator_coeff U p x x
  rw [hx] at hCoeff
  have hRe := (Complex.continuous_re.tendsto _).comp hCoeff
  have hSq : Tendsto (fun g => ‖U g x - x‖ ^ 2) (p : Filter G) (𝓝 (0 : ℝ)) := by
    have hRe' : Tendsto (fun g => (⟪x, U g x⟫_ℂ).re) (p : Filter G) (𝓝 (‖x‖ ^ 2)) := by
      have heq : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
      simpa only [Function.comp_def, heq] using hRe
    have hlim := (tendsto_const_nhds (x := ‖x‖ ^ 2 + ‖x‖ ^ 2)).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hRe')
    have hEq (g : G) : ‖U g x - x‖ ^ 2 = ‖x‖ ^ 2 + ‖x‖ ^ 2 - 2 * (⟪x, U g x⟫_ℂ).re := by
      rw [norm_sub_sq (𝕜 := ℂ), (U g).norm_map, ← inner_conj_symm (U g x) x]
      change ‖x‖ ^ 2 - 2 * (star (⟪x, U g x⟫_ℂ)).re + ‖x‖ ^ 2 = _
      rw [Complex.star_def, Complex.conj_re]
      ring
    have hz : ‖x‖ ^ 2 + ‖x‖ ^ 2 - 2 * ‖x‖ ^ 2 = 0 := by ring
    simpa only [hEq, hz] using hlim
  rw [Metric.tendsto_nhds] at hSq ⊢
  intro ε hε
  filter_upwards [hSq (ε ^ 2) (sq_pos_of_pos hε)] with g hg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hg
  rw [dist_eq_norm]
  by_contra! h
  exact hg.not_ge (pow_le_pow_left₀ hε.le h 2)

/-- A vector fixed by a free ultrafilter is rigid along an escaping sequence. -/
theorem isRigidVector_of_ultrafilter_fixed [Countable G] (p : Ultrafilter G)
    (hp : p ∈ freeUltrafilters G) (x : H) (hx : ultrafilterOperator U p x = x) :
    IsRigidVector U x := by
  obtain ⟨e, he⟩ := exists_injective_nat G
  let _ : (cofinite : Filter G).IsCountablyGenerated := by
    rw [← he.comap_cofinite_eq, Nat.cofinite_eq_atTop]
    infer_instance
  let f := fun g : G => U g x
  let l : Filter G := cofinite ⊓ comap f (𝓝 x)
  have hpl : (p : Filter G) ≤ l :=
    le_inf hp (tendsto_orbit_of_ultrafilter_fixed U p x hx).le_comap
  let _ : NeBot l := neBot_of_le hpl
  obtain ⟨g, hg⟩ := Filter.exists_seq_tendsto l
  refine ⟨g, hg.mono_right inf_le_left, ?_⟩
  intro y
  have hnorm : Tendsto (f ∘ g) atTop (𝓝 x) := tendsto_comap.comp (hg.mono_right inf_le_right)
  exact ((InnerProductSpace.toDual ℂ H y).continuous.tendsto x).comp hnorm

/-- Proposition 5. Mild mixing is precisely mixing along all free idempotent
ultrafilters. -/
theorem isMildlyMixing_iff_isUMixing_freeIdempotents [Countable G] :
    IsMildlyMixing U ↔ IsUMixing U (freeIdempotentUltrafilters G) := by
  constructor
  · intro h p hp
    apply ContinuousLinearMap.ext
    intro x
    apply h
    have hIdem := (ultrafilterOperator_isOrthogonalProjection U p hp).1
    exact isRigidVector_of_ultrafilter_fixed U p hp.1 _
      (congrArg (fun T : H →L[ℂ] H => T x) hIdem)
  · rintro h x ⟨g, hg, hx⟩
    obtain ⟨p, hp, hfix⟩ := exists_freeIdempotent_fixed_of_rigidAlong U g hg x hx
    rw [h p hp, zero_apply] at hfix
    exact hfix.symm

end Mixing
end
