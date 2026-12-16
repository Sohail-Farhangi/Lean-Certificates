module

public import NilBohr.AlweissJoining
public import NilBohr.BoundedDecoder
public import NilBohr.AlweissGraph
public import NilBohr.AlweissFrequencies

/-!
# The Alweiss construction from two properties of nilrotations

A dimension bound for the minimal systems realizing matrix dilations is
uniform in the entries of the matrix. A second bound controls the dimensions
of torus factors of these systems. The joint return fiber and its factor map
are constructed in `AlweissJoining`. The proof does not require quantitative
equidistribution.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss

open ProLimits NilSystems TopologicalReturnTimes SizeFunction ReverseModels
open WeightedMatrices PolynomialRounding TopologicalSpace

/-- A nilrotation on a space of dimension at most `D`. -/
def IsNilDim (D : ℕ) : SystemClass := fun X _ T =>
  ∃ M : Nilrotation, Module.finrank ℝ M.E ≤ D ∧
    ∃ e : X ≃ₜ (M.G ⧸ M.Γ), ∀ x, e (T x) = M.g • e x

/-- A strengthening of `OrbitInput IsNil`. Only the ambient dimension
and the dilation exponents enter the bound, independently of the entries. -/
def BoundedOrbitInput : Prop :=
  ∀ V : ℕ, ∃ D : ℕ, ∀ n : ℕ, n ≤ V → ∀ a : Fin n → ℕ, StrictMono a →
    (∀ i, a i ≤ V) → ∀ B : Matrix (Fin n) (Fin n) ℝ, UnitUpper B →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
        IsNilDim D X T ∧ ForwardMinimal T ∧ ∃ (x : X) (F : X → ℝ), Continuous F ∧
          ∀ d : ℕ, F (T^[d] x) = size (dilate a (d : ℝ) B)

theorem orbit_of_bounded (h : BoundedOrbitInput) : OrbitInput IsNil := by
  intro n a ha B hB
  obtain ⟨D, hD⟩ := h (n + Finset.univ.sup a)
  obtain ⟨X, τ, hc, hm, hn, T, ⟨M, _, e, he⟩, ht, hx⟩ :=
    hD n (Nat.le_add_right _ _) a ha
      (fun i => (Finset.le_sup (f := a) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)) B hB
  exact ⟨X, τ, hc, hm, hn, T, ⟨M, e, he⟩, ht, hx⟩

abbrev Torus (N : ℕ) := Fin N → UnitAddCircle

def torusPoint (N : ℕ) (x : ℕ → ℝ) : Torus N := fun i => (x i : UnitAddCircle)

/-- Recover real coordinate estimates from membership in a fiber. -/
theorem approximate_fiber {X : Type} [TopologicalSpace X] (T : X ≃ₜ X)
    {x : X} {F : X → ℝ} (hF : Continuous F) (hzero : F x = 0)
    {N : ℕ} {a y : ℕ → ℝ}
    (hjoint : (x, torusPoint N y) ∈ closure
      (Set.range fun n : ℕ => (T^[n+1] x, (n+1) • torusPoint N a)))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ d : ℕ, 0 < d ∧ F (T^[d] x) < δ ∧ ∃ z : ℕ → ℤ, ∀ j, j < N →
      |(d : ℝ) * a j - z j - y j| ≤ ε := by
  let U := F ⁻¹' Set.Iio δ
  let W := ⋂ i : Fin N, (fun b : Torus N => b i) ⁻¹' Metric.ball (torusPoint N y i) ε
  have hU : IsOpen U := isOpen_Iio.preimage hF
  have hW : IsOpen W := isOpen_iInter_of_finite fun i =>
    Metric.isOpen_ball.preimage (continuous_apply i)
  have hmem : (x, torusPoint N y) ∈ U ×ˢ W :=
    ⟨show F x < δ from hzero.trans_lt hδ, Set.mem_iInter.mpr fun i =>
      Metric.mem_ball_self hε⟩
  obtain ⟨_, ⟨h1, h2⟩, n, rfl⟩ := mem_closure_iff.mp hjoint _ (hU.prod hW) hmem
  let d := n + 1
  refine ⟨d, Nat.succ_pos _, h1, fun j => round ((d : ℝ) * a j - y j), ?_⟩
  intro j hj
  have hd : dist (d • (a j : UnitAddCircle)) (y j : UnitAddCircle) < ε :=
    Metric.mem_ball.mp (Set.mem_iInter.mp h2 ⟨j, hj⟩)
  rw [dist_eq_norm, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_sub,
    UnitAddCircle.norm_eq] at hd
  rw [sub_right_comm]
  exact hd.le

/-- A coordinate form of the torus rank bound. Independent new rotation
coordinates force the closed subgroup to contain a linear graph of
codimension at most `C`. The old coordinates are allowed to be dependent. -/
def GraphRankInput : Prop :=
  ∀ D : ℕ, ∀ s : Prefix, ∃ C : ℕ, ∀ t : Prefix, s.Extends t → IndependentTail s t →
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
      (T : X ≃ₜ X), IsNilDim D X T → ForwardMinimal T →
    ∀ H : AddSubgroup (Torus t.len), IsClosed (H : Set (Torus t.len)) →
    ∀ π : X → Torus t.len ⧸ H, Continuous π →
      (∀ y, π (T y) = π y + (torusPoint t.len t.freq : Torus t.len ⧸ H)) →
      ∃ G : Graph C, G.free ⊆ Finset.range t.len ∧ t.len ≤ G.free.card + C ∧
        ∀ x : ℕ → ℝ, (∀ j, j ∉ G.free → x j = 0) → torusPoint t.len (G.point x) ∈ H

theorem graph_of_orbits (horbit : BoundedOrbitInput) (hrank : GraphRankInput) :
    GraphInput := by
  intro s k
  obtain ⟨D, hD⟩ := horbit (k * (k + 1) * (k + 1))
  obtain ⟨C, hC⟩ := hrank D s
  refine ⟨C, ?_⟩
  intro L
  obtain ⟨t, hst, hlen, hind⟩ := independent_extension s (C + L)
  refine ⟨t, hst, ?_⟩
  intro m _ hmk P hP
  obtain ⟨n, hn, a, B, ha, hb, hB, hdec⟩ := bounded_decoder (D := k) P
    (fun i => (degree_le_complexity (P i)).trans (hP i))
  have hm : m * (k + 1) * (k + 1) ≤ k * (k + 1) * (k + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmk)
  obtain ⟨X, τ, hc, hmtr, hne, T, hT, hmin, x, F, hF, hvalue⟩ :=
    hD n (hn.trans hm) a ha (fun i => (hb i).trans hm) B hB
  have hzero : F x = 0 := by
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, dilate_zero a ha B hB,
      size_one] using hvalue 0
  obtain ⟨H, π, hH, hπ, hfactor, hfiber⟩ :=
    joint_fiber T hmin (torusPoint t.len t.freq) x
  obtain ⟨G, hfree, hcount, hgraph⟩ := hC t hst hind X T hT hmin H hH π hπ hfactor
  refine ⟨G, hfree, by omega, ?_⟩
  intro y hy ε hε
  have hδ : 0 < (min (1/2) ε)^2 := by positivity
  obtain ⟨d, hd, hsmall, hz⟩ :=
    approximate_fiber T hF hzero (hfiber _ (hgraph y hy)) hε hδ
  rw [hvalue] at hsmall
  exact ⟨d, hd, hdec d hd ε hε hsmall, hz⟩

theorem seed_of_orbits (horbit : BoundedOrbitInput) (hrank : GraphRankInput) :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E :=
  seed_of_graph (graph_of_orbits horbit hrank)

end NilBohr.Alweiss
