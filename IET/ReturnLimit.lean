module
public import IET.ReturnNormalized

/-! # Compactness of normalized coordinates with possible disappearing letters -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Return
noncomputable section
open Compress

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {b : ℝ}

structure Limit (S : ℕ → Sample T ι b) where
  x : ι → ℝ
  y : ι → ℝ
  w : ι → ℝ
  A : ι → ℝ
  tx : ∀ i, Tendsto (fun n => (S n).x i) atTop (𝓝 (x i))
  ty : ∀ i, Tendsto (fun n => (S n).y i) atTop (𝓝 (y i))
  tw : ∀ i, Tendsto (fun n => (S n).width i) atTop (𝓝 (w i))
  ta : ∀ i, Tendsto (fun n => (S n).area i) atTop (𝓝 (A i))

theorem limits (h : IntervalModel 0 1 uniform T) (hb : 0 < b) (S : ℕ → Sample T ι b) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Nonempty (Limit (S ∘ s)) := by
  let U := ι → Icc (0:ℝ) 1
  let v (n : ℕ) : U × U × U × U :=
    (fun i => ⟨(S n).x i, ((S n).domain i).1, by
        linarith [((S n).domain i).2, (S n).width_pos i]⟩,
     fun i => ⟨(S n).y i, ((S n).target i).1, by
        linarith [((S n).target i).2, (S n).width_pos i]⟩,
     fun i => ⟨(S n).width i, ((S n).width_pos i).le, by
        linarith [((S n).domain i).1, ((S n).domain i).2]⟩,
     fun i => ⟨(S n).area i, (mul_pos hb ((S n).width_pos i)).le.trans
        ((S n).area_bounds h i).1, ((S n).area_bounds h i).2⟩)
  obtain ⟨p,s,hs,he⟩ := CompactSpace.tendsto_subseq v
  have hc (a : ℕ → U) (z : U) (ha : Tendsto a atTop (𝓝 z)) (i : ι) :
      Tendsto (fun n => (a n i : ℝ)) atTop (𝓝 (z i : ℝ)) :=
    (continuous_subtype_val.tendsto _).comp ((continuous_apply i).tendsto z |>.comp ha)
  exact ⟨s,hs,⟨fun i => p.1 i,fun i => p.2.1 i,fun i => p.2.2.1 i,fun i => p.2.2.2 i,
    hc (fun n => (v (s n)).1) p.1 he.fst_nhds,
    hc (fun n => (v (s n)).2.1) p.2.1 he.snd_nhds.fst_nhds,
    hc (fun n => (v (s n)).2.2.1) p.2.2.1 he.snd_nhds.snd_nhds.fst_nhds,
    hc (fun n => (v (s n)).2.2.2) p.2.2.2 he.snd_nhds.snd_nhds.snd_nhds⟩⟩

namespace Limit
variable {S : ℕ → Sample T ι b} (L : Limit S)

omit [Fintype ι] in
theorem nonneg (i : ι) : 0 ≤ L.w i :=
  ge_of_tendsto' (L.tw i) fun n => ((S n).width_pos i).le

theorem sum : ∑ i, L.w i = 1 := by
  have hh := tendsto_finsetSum Finset.univ (fun i _ => L.tw i)
  exact tendsto_nhds_unique hh <| tendsto_const_nhds.congr'
    (.of_forall fun n => (S n).sum.symm)

omit [Fintype ι] in
theorem roof {i : ι} (hi : 0 < L.w i) :
    Tendsto (fun n => (S n).size * ((S n).height i : ℝ)) atTop (𝓝 (L.A i / L.w i)) := by
  apply ((L.ta i).div (L.tw i) hi.ne').congr'
  exact .of_forall fun n => by
    simp only [Pi.div_apply]
    rw [(S n).area_eq, mul_div_cancel_right₀ _ ((S n).width_pos _).ne']

omit [Fintype ι] in
theorem roof_lower {i : ι} (hi : 0 < L.w i) : b ≤ L.A i / L.w i :=
  ge_of_tendsto' (L.roof hi) fun n => (S n).lower _ ((S n).mem i)

end Limit
end
end IET.Return
