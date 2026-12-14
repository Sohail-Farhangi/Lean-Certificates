module

public import NilBohr.SizeSequences
public import NilBohr.Routes
public import NilBohr.SyndeticReturns

/-!
# A concrete minimal arithmetic model of weighted dilations

The coloring theorem and the finite-sums form of van der Waerden's theorem
imply that every arithmetic neighborhood is syndetic. This supplies
minimality of the orbit closures constructed in `SizeSequences`. The two
reverse implications can therefore be proved for `ArithmeticSystem`
without assuming any structural results about nilsystems.
-/

@[expose] public section
noncomputable section

namespace NilBohr

open Filter Set Function TopologicalSpace Arithmetic
open scoped Topology

/-- A thick set of common differences works for every binary coloring. -/
theorem Thick.twoLarge {S : Set ℕ} (h : Thick S) : TwoLarge S := by
  intro k _ c
  obtain ⟨b,hb⟩ := SyndeticReturns.syndetic_colored_steps (fun n => c (n+1)) k
  obtain ⟨a,ha,hs⟩ := h b
  obtain ⟨j,hj,hd,x,hx⟩ := hb a ha
  refine ⟨x + 1, a + j, Nat.succ_pos _, hd, hs _ hj, ?_⟩
  intro l hl
  rw [show x + 1 + l * (a + j) = x + l * (a + j) + 1 by omega]
  exact hx l hl.le

/-- All filter members have bounded gaps. -/
theorem Arithmetic.syndetic_of_mem {S : Set ℕ} (h : S ∈ arithmeticFilter) : Syndetic S := by
  by_contra hn
  have hr := Theorems.twoLarge_nilBohrRecurrent (thick_compl_of_not_syndetic hn).twoLarge
  obtain ⟨m, hm, P, ε, hε, hs⟩ := mem_arithmeticFilter.mp h
  obtain ⟨d, hd, hdS, hP⟩ := hr m hm P ε hε
  exact hdS (hs ⟨hd,hP⟩)

namespace ArithmeticOrbits

variable {X : Type} [TopologicalSpace X] (T : X ≃ₜ X) (x : X)

def hull := closure (range (fun d : ℕ => T^[d] x))

theorem mem_hull : x ∈ hull T x := subset_closure (mem_range_self (f := fun d : ℕ => T^[d] x) 0)

theorem hull_maps : MapsTo T (hull T x) (hull T x) := by
  apply MapsTo.closure _ T.continuous
  rintro _ ⟨d, rfl⟩
  exact ⟨d+1, iterate_succ_apply' T d x⟩

variable [RegularSpace X]

/-- A point with arithmetic returns is uniformly recurrent. Every positive
orbit in the closure consequently meets every open set meeting the closure. -/
theorem hit_open (h : Tendsto (fun d : ℕ => T^[d] x) arithmeticFilter (𝓝 x))
    {U : Set X} (hU : IsOpen U) (hu : (U ∩ hull T x).Nonempty)
    {y : X} (hy : y ∈ hull T x) :
    ∃ d : ℕ, 0 < d ∧ T^[d] y ∈ U := by
  obtain ⟨z,hzu,hz⟩ := hu
  obtain ⟨_,hw,m,rfl⟩ := mem_closure_iff.mp hz U hU hzu
  obtain ⟨V,hv,hc,hsub⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hw)
  have hv' : ∀ᶠ d : ℕ in arithmeticFilter, T^[m] (T^[d] x) ∈ V :=
    ((T.continuous.iterate m).continuousAt.tendsto.comp h).eventually hv
  obtain ⟨b,hb⟩ := syndetic_of_mem hv'
  let W : Set X := ⋃ j ∈ Finset.range (b+1), ((T : X → X)^[m + (1 + j)]) ⁻¹' V
  have hW : IsClosed W := isClosed_biUnion_finset fun _ _ =>
    hc.preimage (T.continuous.iterate _)
  have hcvr : hull T x ⊆ W := by
    apply closure_minimal _ hW
    rintro _ ⟨n, rfl⟩
    obtain ⟨j,hj,hjv⟩ := hb (n+1) (Nat.succ_pos _)
    refine mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
    change T^[m + (1+j)] (T^[n] x) ∈ V
    change T^[m] (T^[n+1+j] x) ∈ V at hjv
    rw [← iterate_add_apply, show m + (1+j) + n = m + (n+1+j) by omega, iterate_add_apply]
    exact hjv
  obtain ⟨j,_,hjy⟩ := mem_iUnion₂.mp (hcvr hy)
  exact ⟨m + (1+j), by omega, hsub hjy⟩

/-- Restrict the homeomorphism to the full compact orbit closure. -/
theorem restrict (h : ∀ y ∈ hull T x, Tendsto (fun d : ℕ => T^[d] y) arithmeticFilter (𝓝 y)) :
    ∃ R : hull T x ≃ₜ hull T x, Semiconj (Subtype.val : hull T x → X) R T ∧
      ForwardMinimal R ∧ ArithmeticSystem (hull T x) R := by
  let K := hull T x
  have hm := hull_maps T x
  have hx := h x (mem_hull T x)
  have hinv : K = T ⁻¹' K := by
    ext y
    refine ⟨fun hy => hm hy, fun hy => ?_⟩
    by_contra hn
    have hnon : ((T '' K)ᶜ ∩ K).Nonempty := by
      refine ⟨T y, ?_, hy⟩
      rintro ⟨w, hw, hw'⟩
      exact hn (T.injective hw' ▸ hw)
    have hc : IsClosed K := isClosed_closure
    obtain ⟨d, hd, hdU⟩ := hit_open T x hx (T.isClosedMap K hc).isOpen_compl hnon (mem_hull T x)
    cases d with
    | zero => omega
    | succ d => exact hdU ⟨_, hm.iterate d (mem_hull T x), (iterate_succ_apply' T d x).symm⟩
  let R : K ≃ₜ K := T.sets hinv
  have hr : Semiconj (Subtype.val : K → X) R T := fun _ => rfl
  refine ⟨R, hr, ?_, ?_⟩
  · intro y U hU hne
    obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨z,hz⟩ := hne
    obtain ⟨d,hd,hdv⟩ := hit_open T x hx hV ⟨z,hz,z.property⟩ y.property
    refine ⟨d,hd,?_⟩
    change (R^[d] y).val ∈ V
    rwa [hr.iterate_right d y]
  · intro y
    apply hasSpecialReturnNeighborhoods_of_tendsto
    apply tendsto_subtype_rng.mpr
    exact (h _ y.property).congr (fun d => (hr.iterate_right d y).symm)

end ArithmeticOrbits

namespace SizeSequences

open WeightedMatrices PolynomialRounding SizeFunction ReverseModels
open ArithmeticOrbits ProLimits NilSystems

/-- The size model demanded by the decoder, constructed as a minimal
two-sided real shift on a compact set. -/
theorem arithmetic_orbit_input : OrbitInput ArithmeticSystem := by
  intro n a ha B hB
  let A := polynomialLift a B
  let x := observe A
  let K := hull shift x
  obtain ⟨hc,hr⟩ := orbit_closure a ha.monotone A (lift_unitUpper _ _ hB) (lift_degreeBound _ _)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let u : K := ⟨x, mem_hull shift x⟩
  let : Nonempty K := ⟨u⟩
  obtain ⟨R,hcomm,hmin,hK⟩ := ArithmeticOrbits.restrict shift x hr
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    R,hK,hmin,u,fun v => v.val 0,(continuous_apply _).comp continuous_subtype_val,?_⟩
  intro d
  change (R^[d] u).val 0 = _
  rw [hcomm.iterate_right d u, shift_iterate]
  change observe A (0+d) = _
  simp only [observe, A, zero_add, Int.cast_natCast, lift_eval]

theorem arithmetic_pointwise_iff (S : Set ℕ) :
    NilBohrRecurrent S ↔ Pointwise ArithmeticSystem S :=
  ⟨theorem41_iff.mp arithmetic_system_returns S, arithmetic_of_pointwise
    (point_models arithmetic_orbit_input)⟩

theorem arithmetic_multiple_iff (S : Set ℕ) :
    NilBohrRecurrent S ↔ Multiple ArithmeticSystem S :=
  ⟨multiple_of_theorem41 arithmetic_system_returns, arithmetic_of_multiple
    (multiple_models arithmetic_orbit_input)⟩

/-- Unconditional inverse-limit equivalence for the class of arithmetic
systems. No identification with the class of Lie nilsystems is used. -/
theorem arithmetic_proposition_4_2 (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro ArithmeticSystem) S) ∧
    (Pointwise (IsPro ArithmeticSystem) S ↔ Multiple (IsPro ArithmeticSystem) S) :=
  proposition_4_2 (arithmetic_pointwise_iff S)
    ((arithmetic_pointwise_iff S).symm.trans (arithmetic_multiple_iff S))

end SizeSequences
end NilBohr
