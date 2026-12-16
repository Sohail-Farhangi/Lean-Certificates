module
public import Katznelson.Spectral

/-! Positive upper Banach density is expressed by a fixed positive
proportion on intervals of arbitrarily large lengths m+1. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory Filter Topology

open Classical in
def offsets (A : Set ℤ) (a : ℤ) (m : ℕ) :=
  (Finset.range (m+1)).filter fun i : ℕ => a+i ∈ A

theorem mem_offsets {A : Set ℤ} {a : ℤ} {m i : ℕ} :
    i ∈ offsets A a m ↔ i < m+1 ∧ a+i ∈ A := by
  simp [offsets]

def Positive (A : Set ℤ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ m ≥ N, ∃ a : ℤ,
    δ * ((m:ℝ)+1) ≤ (offsets A a m).card

def Diff (A : Set ℤ) := {n : ℤ | ∃ a ∈ A, a+n ∈ A}

theorem Positive.blocks {A : Set ℤ} (h : Positive A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ (m : ℕ) (B : Block m), N ≤ m ∧
      δ ≤ (B.F.card:ℝ) / period m ∧
      ∀ n ∉ Diff A, ∀ i ∈ B.F, ∀ j ∈ B.F, (i:ℤ)+n ≠ j := by
  classical
  obtain ⟨δ,hδ,h⟩ := h
  refine ⟨δ/2,by positivity,fun N => ?_⟩
  obtain ⟨m,hm,a,ha⟩ := h N
  have hp : 0 < ((offsets A a m).card:ℝ) :=
    lt_of_lt_of_le (by positivity) ha
  let B : Block m := ⟨offsets A a m,Finset.filter_subset _ _,
    Finset.card_pos.mp (by exact_mod_cast hp)⟩
  refine ⟨m,B,hm,?_,?_⟩
  · change δ/2 ≤ ((offsets A a m).card:ℝ) / period m
    have hmp : 0 < period m := by unfold period; omega
    rw [le_div_iff₀ (by positivity)]
    unfold period
    push_cast
    linarith
  · intro n hn i hi j hj he
    apply hn
    exact ⟨_,(mem_offsets.mp hi).2,by rw [add_assoc,he]; exact (mem_offsets.mp hj).2⟩

theorem Positive.spectral {A : Set ℤ} (h : Positive A) :
    ∃ μ : ProbabilityMeasure Torus, 0 < (μ : Measure Torus) {0} ∧
      ∀ n ∉ Diff A, fourier μ n = 0 := by
  classical
  obtain ⟨δ,hδ,h⟩ := h.blocks
  choose m B hm hd hdif using h
  let ν (k : ℕ) := (B k).law
  obtain ⟨μ,_,φ,hφ,hμ⟩ := isCompact_univ.tendsto_subseq
    (x := ν) (fun _ => Set.mem_univ _)
  refine ⟨μ,?_,?_⟩
  · have hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ
      (isClosed_singleton (x := (0:Torus)))
    refine (ENNReal.ofReal_pos.mpr hδ).trans_le (le_trans ?_ hu)
    refine le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall fun j => ?_))
    exact (ENNReal.ofReal_le_ofReal (hd (φ j))).trans (B (φ j)).lower_atom
  intro n hn
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ
    (BoundedContinuousFunction.mkOfCompact ⟨_,ch_cont n⟩)
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n.natAbs)] with j hj
  exact ((B (φ j)).law_zero (le_trans hj (hm _)) (hdif _ n hn)).symm

end Katznelson
end
