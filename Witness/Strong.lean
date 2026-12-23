module
public import Witness.Bohr
/-! Strong limits along one set and rigidity along its doubles. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter
open scoped Topology

def via (S : Set ℕ) : Filter ℕ := atTop ⊓ principal S
theorem via_iff {S : Set ℕ} {P : ℕ → Prop} :
    (∀ᶠ n in via S, P n) ↔ ∃ B, ∀ n ≥ B, n ∈ S → P n :=
  mem_inf_principal.trans eventually_atTop

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : Set ℕ} {U : Rep H} {V : H ≃ₗᵢ[ℂ] H}

def StrongFlip (U : Rep H) (V : H ≃ₗᵢ[ℂ] H) (S : Set ℕ) : Prop :=
  ∀ x, Tendsto (fun n => U (atTime n) x) (via S) (𝓝 (V x))

def RigidDoubles (U : Rep H) (S : Set ℕ) : Prop :=
  ∀ x, Tendsto (fun n => U (atTime (2*n)) x) (via S) (𝓝 x)

def Eigen (U : Rep H) (x : H) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ U step x = z • x

theorem atTime_add (n m : ℕ) : atTime (n+m) = atTime n * atTime m := by
  unfold atTime
  rw [Nat.cast_add]
  rfl

theorem powers_scalar {z : ℂ} {x : H} (h : U step x = z • x) (n : ℕ) :
    U (atTime n) x = z^n • x := by
  induction n with
  | zero => rw [show atTime 0 = 1 by rfl,map_one,pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [atTime_add,map_mul]
    change U (atTime n) (U step x) = _
    rw [h,map_smul,ih,smul_smul,pow_succ']

theorem StrongFlip.doubles (h : StrongFlip U V S) (hv : Function.Involutive V) :
    RigidDoubles U S := by
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp (h x) _ (half_pos he),
    Metric.tendsto_nhds.mp (h (V x)) _ (half_pos he)] with n hx hy
  rw [hv] at hy
  rw [two_mul,atTime_add,map_mul]
  let u := U (atTime n)
  change dist (u (u x)) x < ε
  apply lt_of_le_of_lt (dist_triangle _ (u (V x)) _)
  rw [u.isometry.dist_eq]
  exact (add_lt_add hx hy).trans_eq (add_halves ε)

theorem StrongFlip.fixed (h : StrongFlip U V S) (hc : ColorReturns S) {x : H}
    (he : Eigen U x) : V x = x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨z,hz,hu⟩ := he
  by_contra hne
  have hδ := half_pos (dist_pos.mpr hne)
  have hxp := norm_pos_iff.mpr hx
  obtain ⟨B,hB⟩ := via_iff.mp (Metric.tendsto_nhds.mp (h x) _ hδ)
  obtain ⟨n,hn,hn',he⟩ := hc.character hz B (div_pos hδ hxp)
  have hb := hB n hn'.le hn
  have ht : dist (U (atTime n) x) x < dist (V x) x / 2 := by
    rw [powers_scalar hu,dist_eq_norm,show z^n • x - x = (z^n-1) • x by rw [sub_smul,one_smul],norm_smul]
    exact (lt_div_iff₀ hxp).mp he
  have heq := dist_triangle (V x) (U (atTime n) x) x
  rw [dist_comm (V x) (U (atTime n) x)] at heq
  linarith
end Witness
