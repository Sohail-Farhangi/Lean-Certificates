module
public import Katznelson.MatchCover
public import Katznelson.MatchHall

/-! Hall deficit from the disjoint neighborhoods of a subset and of the non-neighbors of that subset. The two coupling errors are paid exactly once. -/
@[expose] public section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

variable {m : ℕ} {f : Fin m → Spin} {δ α : ℝ}

def neighbours (δ : ℝ) (f g : Fin m → Spin) (i : Fin m) :=
  univ.filter (fun j => dist (f i) (g j) < 2*δ)

def cloud (δ : ℝ) (f : Fin m → Spin) (s : Finset (Fin m)) :=
  ⋃ i ∈ s, Metric.ball (f i) δ

theorem cloud_measurable (s : Finset (Fin m)) :
    MeasurableSet (cloud δ f s) :=
  (isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => Metric.isOpen_ball))).measurableSet

theorem covers (s : Finset (Fin m)) (i : Fin m) (hi : i ∈ s) (x : Spin)
    (h : dist (f i) x < δ) : x ∈ cloud δ f s :=
  Set.mem_iUnion₂.mpr ⟨i,hi,Metric.mem_ball.mpr (by rwa [dist_comm])⟩

theorem separated (f g : Fin m → Spin) (s : Finset (Fin m)) :
    Disjoint (cloud δ f s) (cloud δ g (s.biUnion (neighbours δ f g))ᶜ) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,ha⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨j,hj,hb⟩ := Set.mem_iUnion₂.mp hy
  apply (mem_compl.mp hj)
  refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [two_mul]
  exact (dist_triangle _ x _).trans_lt (add_lt_add
    (by rw [dist_comm]; exact Metric.mem_ball.mp ha) (Metric.mem_ball.mp hb))

theorem deficit (hm : 0 < m) (hf : Coupled law f δ α) (u v u' v' : Spin)
    (s : Finset (Fin m)) :
    s.card ≤ (s.biUnion (neighbours δ (twist u v ∘ f) (twist u' v' ∘ f))).card +
      ⌊2*α*m⌋₊ := by
  let t := s.biUnion (neighbours δ (twist u v ∘ f) (twist u' v' ∘ f))
  let L := cloud δ (twist u v ∘ f) s
  let R := cloud δ (twist u' v' ∘ f) tᶜ
  have hc : law.real L + law.real R ≤ 1 := by
    rw [← measureReal_union (show Disjoint L R from separated _ _ _) (cloud_measurable _)]
    simp
  have hl := volume hf u v s (show MeasurableSet L from cloud_measurable _) (covers _)
  have hr := volume hf u' v' tᶜ (show MeasurableSet R from cloud_measurable _) (covers _)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m)] at hl hr
  have he : ((tᶜ.card:ℝ)) + t.card = m := by
    exact_mod_cast (card_compl_add_card t).trans (Fintype.card_fin m)
  change s.card ≤ t.card + _
  rcases le_total s.card t.card with h|h
  · omega
  rw [add_comm,← Nat.sub_le_iff_le_add]
  apply Nat.le_floor
  rw [Nat.cast_sub h]
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m)]


theorem pair (hm : 0 < m) (hf : Coupled law f δ α) (ha : 0 ≤ α) (u v u' v' : Spin) :
    ∃ σ : Equiv.Perm (Fin m), ∀ C : Finset (Fin m),
      (∀ i ∈ C, 2*δ ≤ dist (twist u v (f i)) (twist u' v' (f (σ i)))) →
        (C.card:ℝ) ≤ 2*α*m := by
  obtain ⟨σ,hσ⟩ := fill _ (deficit hm hf u v u' v')
  refine ⟨σ,fun C hC => le_trans ?_ (Nat.floor_le (by positivity : 0 ≤ 2*α*m))⟩
  norm_cast
  apply hσ
  exact fun i hi he => not_lt.mpr (hC i hi) (mem_filter.mp he).2

end Katznelson.Pairing
end
