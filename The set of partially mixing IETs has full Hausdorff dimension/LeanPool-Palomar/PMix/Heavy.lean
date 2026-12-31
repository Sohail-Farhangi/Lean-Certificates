module

public import PMix.WalkLaw
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Finite extremal families in stationary laws -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Set Function
open scoped ENNReal
namespace PMix.Window

variable {X ι F : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem finite_heavy {f : F → Set X} {s : Set F} (hm : ∀ a, MeasurableSet (f a))
    (hd : s.Pairwise (AEDisjoint μ on f)) {c : ℝ} (hc : 0 < c) :
    {a | a ∈ s ∧ c ≤ μ.real (f a)}.Finite := by
  by_contra hi
  obtain ⟨n,hn⟩ := exists_nat_gt (μ.real Set.univ / c)
  obtain ⟨t,ht,hcard⟩ := Set.Infinite.exists_subset_card_eq hi n
  have hsub : ↑t ⊆ s := fun a ha ↦ (ht ha).1
  have he := measureReal_biUnion_finset₀ (hd.mono hsub)
    (fun a _ ↦ (hm a).nullMeasurableSet)
  have hh := sum_le_sum (s := t) (fun a ha ↦ (ht ha).2)
  rw [sum_const,hcard,nsmul_eq_mul,← he] at hh
  exact ((div_lt_iff₀ hc).mp hn).not_ge (hh.trans (measureReal_mono (subset_univ _)))

theorem heavy_max {f : F → Set X} {s : Set F} (hm : ∀ a, MeasurableSet (f a))
    (hd : s.Pairwise (AEDisjoint μ on f)) {u : F} (hu : u ∈ s)
    (hp : 0 < μ.real (f u)) :
    ∃ c : ℝ, 0 < c ∧ (∀ a ∈ s, μ.real (f a) ≤ c) ∧
      {a | a ∈ s ∧ μ.real (f a) = c}.Finite ∧
      {a | a ∈ s ∧ μ.real (f a) = c}.Nonempty := by
  classical
  have ht := finite_heavy hm hd hp
  have hu' : u ∈ ht.toFinset := ht.mem_toFinset.mpr ⟨hu,le_rfl⟩
  obtain ⟨a,ha,hh⟩ := exists_max_image ht.toFinset (fun a ↦ μ.real (f a)) ⟨_,hu'⟩
  have h₀ := hh u hu'
  refine ⟨_,hp.trans_le h₀,?_,?_,⟨a,(ht.mem_toFinset.mp ha).1,rfl⟩⟩
  · intro b hb
    rcases le_total (μ.real (f b)) (μ.real (f u)) with h|h
    · exact h.trans h₀
    · exact hh b (ht.mem_toFinset.mpr ⟨hb,h⟩)
  · exact ht.subset fun b hb ↦ ⟨hb.1,h₀.trans_eq hb.2.symm⟩

variable [MetricSpace X] [BorelSpace X] [Fintype ι]

theorem WalkLaw.max_fixed {L : WalkLaw ι X} (hL : L.push μ = μ)
    {s : Set X} (hs : MeasurableSet s)
    (ha : ∀ i, μ.real (L.move i ⁻¹' s) ≤ μ.real s) (i : ι) :
    μ.real (L.move i ⁻¹' s) = μ.real s := by
  by_contra h
  have hlt := lt_of_le_of_ne (ha i) h
  have he := sum_lt_sum (s := Finset.univ)
    (fun j _ ↦ mul_le_mul_of_nonneg_left (ha j) (L.pos j).le)
    ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left hlt (L.pos i)⟩
  rw [← sum_mul,L.sum,one_mul,← L.push_real μ hs,hL] at he
  exact lt_irrefl _ he

end PMix.Window
