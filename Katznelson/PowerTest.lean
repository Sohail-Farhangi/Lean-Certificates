module
public import Katznelson.FullLevels
public import Katznelson.Jet

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

open NilBohr.NilSystems
open scoped Manifold ContDiff

def band (k : ℕ) (α : ℝ) :=
  {n : ℕ | 0 < n ∧ (1:ℝ)/4 ≤ ‖(↑((n:ℝ)^k*α) : UnitAddCircle)‖}

def PointTest (s : ℕ) (D : Set ℕ) : Prop :=
  ∀ M : Nilrotation, (⊤ : Subgroup M.G).lowerCentralSeries s = ⊥ →
    ∀ x : M.G ⧸ M.Γ, ∀ U : Set (M.G ⧸ M.Γ), IsOpen U → x ∈ U →
      ∃ n ∈ D, 0 < n ∧ M.g^n • x ∈ U

theorem powers (s : ℕ) (α : ℝ) (n : ℕ) (i : ℕ) (hi : i ≤ s) :
    (step (speed s α))^[n] (jet s α 0) i = jet s α n i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',Nat.cast_succ,← jet_move _ _ _ i hi]
    cases i with
    | zero => rw [step,step,ih _ hi]
    | succ i => rw [step,step,ih _ hi,ih i (by omega)]

theorem band_passes (s : ℕ) {α : ℝ} (ha : Irrational α) : PointTest s (band (s+1) α) := by
  intro M hc x U hu hx
  let : IsTopologicalGroup M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, M.E) ∞
  let : T2Space (M.G ⧸ M.Γ) := by
    apply (t2Space_iff_of_isOpenQuotientMap (QuotientGroup.isOpenQuotientMap_mk
      (G := M.G) (N := M.Γ))).mpr
    simp only [QuotientGroup.eq]
    exact (show IsClosed (M.Γ : Set M.G) from Subgroup.isClosed_of_discreteTopology).preimage
      (continuous_fst.inv.mul continuous_snd)
  have ht : Total (speed s α) := total_irrational (ha.natCast_mul (Nat.factorial_pos (s+1)).ne')
  obtain ⟨y,hy,he,_,hy'⟩ := fill ht M.g (x,jet s α 0)
    Subgroup.isClosed_of_discreteTopology hc (↑((1:ℝ)/2))
  let V := {v : Joint M.Γ | v.1 ∈ U ∧ (1:ℝ)/4 < ‖v.2 s‖}
  have ho : IsOpen V := (hu.preimage continuous_fst).inter
    (isOpen_lt continuous_const ((continuous_apply s).comp continuous_snd).norm)
  have hv : y ∈ V := ⟨he ▸ hx,by rw [hy',AddCircle.norm_half_period_eq]; norm_num⟩
  obtain ⟨_,⟨h₁,h₂⟩,n,rfl⟩ := mem_closure_iff.mp hy V ho hv
  simp only [run_fst,run_stream,powers _ _ _ s le_rfl,jet_top] at h₁ h₂
  exact ⟨n+1,⟨Nat.succ_pos _,h₂.le⟩,Nat.succ_pos _,h₁⟩

end Katznelson.Steps
end
