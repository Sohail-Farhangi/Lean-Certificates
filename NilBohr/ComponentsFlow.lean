module

public import NilBohr.ComponentsTrap
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# One-parameter subgroups by dyadic approximation

Every sufficiently small x lies on a continuous one-parameter subgroup.
Take the n-th iterated square root of x to the integer power ⌊2ⁿt⌋.
The resulting powers lie in a compact set for each fixed t, and the
multiplicative defect tends to the identity. A common ultralimit in t
gives a homomorphism. Uniform smallness of the dyadic powers gives
continuity at zero.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components.LocalRoots

open Filter Set Function
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] (R : LocalRoots G)

def approx (x : G) (t : ℝ) (n : ℕ) := (R.s^[n] x)^⌊(2:ℝ)^n * t⌋

theorem approx_one {x : G} (hx : x ∈ R.U) (n : ℕ) : R.approx x 1 n = x := by
  have he : ⌊(2:ℝ)^n * 1⌋ = ((2^n : ℕ) : ℤ) := by
    rw [mul_one,← Int.floor_natCast (R := ℝ)]
    push_cast
    rfl
  rw [approx,he,zpow_natCast]
  exact R.pow_roots hx n 0

theorem approx_range {x : G} (hx : x ∈ R.U) (t : ℝ) (n : ℕ) :
    ∃ j : ℕ, j < 2^n ∧ R.approx x t n = (R.s^[n] x)^j * x^⌊t⌋ := by
  have hl : ((2^n : ℕ) : ℤ) * ⌊t⌋ ≤ ⌊(2:ℝ)^n*t⌋ := by
    apply Int.le_floor.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left (Int.floor_le _) (by positivity)
  have hu : ⌊(2:ℝ)^n*t⌋ < ((2^n : ℕ) : ℤ) * (⌊t⌋+1) := by
    apply Int.floor_lt.mpr
    push_cast
    exact mul_lt_mul_of_pos_left (Int.lt_floor_add_one _) (by positivity)
  rw [mul_add,mul_one] at hu
  let j := (⌊(2:ℝ)^n*t⌋ - ((2^n : ℕ) : ℤ) * ⌊t⌋).toNat
  have hj : ⌊(2:ℝ)^n*t⌋ = j + ((2^n : ℕ) : ℤ) * ⌊t⌋ := by unfold j; omega
  refine ⟨j, by omega, ?_⟩
  rw [approx,hj,zpow_add,zpow_mul,zpow_natCast,zpow_natCast]
  rw [show (R.s^[n] x)^(2^n) = x from R.pow_roots hx n 0]

theorem approx_err (x : G) (t u : ℝ) (n : ℕ) :
    (R.approx x t n * R.approx x u n)⁻¹ * R.approx x (t+u) n = 1 ∨
    (R.approx x t n * R.approx x u n)⁻¹ * R.approx x (t+u) n = R.s^[n] x := by
  unfold approx
  rw [mul_add,← zpow_add]
  rcases Int.floor_add_eq_or ((2:ℝ)^n*t) ((2:ℝ)^n*u) with h | h
  · exact Or.inl (by rw [h,inv_mul_cancel])
  · exact Or.inr (by rw [h,zpow_add _ _ (1 : ℤ),zpow_one,inv_mul_cancel_left])

variable [IsTopologicalGroup G] [T2Space G]

theorem mul_limit {x : G} (hx : x ∈ R.U) {L : Ultrafilter ℕ} (hL : (L : Filter ℕ) ≤ atTop)
    (y : ℝ → G) (hy : ∀ t, Tendsto (R.approx x t) L (𝓝 (y t))) (t u : ℝ) :
    y (t+u) = y t * y u := by
  have he : Tendsto (fun n => (R.approx x t n * R.approx x u n)⁻¹ * R.approx x (t+u) n)
      L (𝓝 1) := by
    intro V hv
    rw [mem_map]
    filter_upwards [(R.shrink V hv).filter_mono hL] with n hn
    change (R.approx x t n * R.approx x u n)⁻¹ * R.approx x (t+u) n ∈ V
    rcases R.approx_err x t u n with h | h
    · rw [h]
      exact mem_of_mem_nhds hv
    · rw [h]
      exact hn hx
  exact ((inv_mul_eq_one.mp (tendsto_nhds_unique (((hy t).mul (hy u)).inv.mul (hy (t+u))) he))).symm

omit [T2Space G] in
theorem limit_exists {x : G} (hx : x ∈ R.U) (L : Ultrafilter ℕ)
    {K : Set G} (hc : IsCompact K) (hk : ∀ n k : ℕ, k < 2^n → (R.s^[n] x)^k ∈ K) (t : ℝ) :
    ∃ y : G, Tendsto (R.approx x t) L (𝓝 y) := by
  have hc' : IsCompact ((fun z => z * x^⌊t⌋) '' K) :=
    hc.image (continuous_id.mul continuous_const)
  obtain ⟨y,_,hy⟩ := hc'.ultrafilter_le_nhds' (L.map (R.approx x t)) (by
    change ∀ᶠ n in (L : Filter ℕ), R.approx x t n ∈ ((fun z => z * x^⌊t⌋) '' K)
    apply Eventually.of_forall
    intro n
    obtain ⟨j,hj,he⟩ := R.approx_range hx t n
    exact ⟨_,hk n j hj,he.symm⟩)
  exact ⟨y,hy⟩

variable [LocallyCompactSpace G]

theorem small_pos_limit {x : G} (hx : x ∈ R.U) {L : Ultrafilter ℕ} (hL : (L : Filter ℕ) ≤ atTop)
    (y : ℝ → G) (hy : ∀ t, Tendsto (R.approx x t) L (𝓝 (y t))) {V : Set G}
    (hv : V ∈ 𝓝 (1 : G)) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t → t < a → y t ∈ V := by
  obtain ⟨B,hb,hv',hc⟩ := local_compact_nhds hv
  obtain ⟨m,hm⟩ := (R.shrink _ (R.dyadic_small B hb)).exists
  have hs := hm hx
  refine ⟨((2:ℝ)^m)⁻¹,by positivity,?_⟩
  intro t ht ht'
  have ht'' : (2:ℝ)^m * t < 1 := by
    calc
      _ < (2:ℝ)^m * ((2:ℝ)^m)⁻¹ := mul_lt_mul_of_pos_left ht' (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  apply hv'
  apply hc.isClosed.mem_of_tendsto (hy t)
  filter_upwards [(eventually_ge_atTop m).filter_mono hL] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hl : 0 ≤ ⌊(2:ℝ)^(m+k)*t⌋ := Int.floor_nonneg.mpr (by positivity)
  have hu : ⌊(2:ℝ)^(m+k)*t⌋ < ((2^k : ℕ) : ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    rw [Nat.add_comm,pow_add,mul_assoc]
    exact mul_lt_of_lt_one_right (by positivity) ht''
  specialize hs k ⌊(2:ℝ)^(m+k)*t⌋.toNat (by omega)
  rw [← zpow_natCast,Int.toNat_of_nonneg hl,← iterate_add_apply,Nat.add_comm k m] at hs
  exact hs

theorem one_parameter (R : LocalRoots G) :
    ∃ W ∈ 𝓝 (1 : G), ∀ x ∈ W, ∃ φ : Multiplicative ℝ →* G,
      Continuous φ ∧ φ (Multiplicative.ofAdd 1) = x := by
  obtain ⟨K,hc,hk⟩ := exists_compact_mem_nhds (1 : G)
  refine ⟨_,inter_mem (R.ho.mem_nhds R.h1) (R.dyadic_small _ hk),?_⟩
  intro x hx
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have hL : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  choose y hy using R.limit_exists hx.1 L hc hx.2
  have hadd := R.mul_limit hx.1 hL y hy
  have hzero : y 0 = 1 :=
    tendsto_nhds_unique (hy 0) (tendsto_const_nhds.congr (fun n => by simp [approx]))
  have hone : y 1 = x :=
    tendsto_nhds_unique (hy 1) (tendsto_const_nhds.congr (fun n => (R.approx_one hx.1 n).symm))
  let φ : Multiplicative ℝ →* G :=
    { toFun := fun t => y t.toAdd
      map_one' := hzero
      map_mul' := fun t u => hadd t.toAdd u.toAdd }
  refine ⟨φ,continuous_of_tendsto_nhds_one φ ?_,hone⟩
  change Tendsto y (𝓝 0) (𝓝 1)
  intro V hv
  rw [mem_map]
  have hi : (fun u : G => u⁻¹) ⁻¹' V ∈ 𝓝 (1 : G) :=
    continuous_inv.continuousAt (by rwa [inv_one])
  obtain ⟨a,ha,ht⟩ := R.small_pos_limit hx.1 hL y hy (inter_mem hv hi)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr ha) ha] with t h
  change y t ∈ V
  rcases le_total 0 t with hp|hp
  · exact (ht t hp h.2).1
  · have he : y t = (y (-t))⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← hadd,neg_add_cancel,hzero])
    rw [he]
    exact (ht (-t) (neg_nonneg.mpr hp) (neg_lt.mp h.1)).2

end NilBohr.NilSystems.Components.LocalRoots
