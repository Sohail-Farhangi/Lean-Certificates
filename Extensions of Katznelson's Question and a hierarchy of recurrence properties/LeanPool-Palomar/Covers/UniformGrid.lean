module
public import Covers.Mesh
public import Covers.Resampling

/-! A finite averaging family erases arbitrary left factors, uniformly over a compact family of tests. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Refreshing
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Stages Spin Finset

variable {P : Type} [TopologicalSpace P] [CompactSpace P]

def Scrubs (F : Refresh) (s : Grid) (f : P → Locks → ℝ) (ε : ℝ) :=
  ∀ p d k l, |s.view F (f p) d k - s.view F (f p) d l| ≤ ε

theorem uniform_grid {f : P → Locks → ℝ} (hf : Continuous (uncurry f)) {ε : ℝ} (he : 0 < ε) :
    ∃ F : Refresh, ∃ s : Grid, Scrubs F s f ε := by
  classical
  obtain ⟨I,ρ,hρ,close⟩ := mesh hf (half_pos he)
  let a := ε/2/((I.card:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨_,δ,hd,hd'⟩ := mesh hf (by positivity : 0 < a/4)
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hf.abs.continuousOn
  obtain ⟨F,m,hm,hg⟩ := even_grid (lt_of_lt_of_le one_pos (le_max_left (1:ℝ) M)) hd ha
  obtain ⟨s,hs⟩ := replace_set hd hm hg I
  refine ⟨F,s,fun p d k l => ?_⟩
  let u : Locks := fun i => if i ∈ I then l i else k i
  have ht : Traced (max 1 M) δ a (f p) :=
    ⟨hf.comp (f:=fun x => (p,x)) (continuous_const.prodMk continuous_id),
      fun x => (hM ⟨(p,x),mem_univ _,rfl⟩).trans (le_max_right _ _),
      fun x y h => hd' p x y (fun i _ => h i)⟩
  have hb : (I.card:ℝ)*a ≤ ε/2 := by
    have hh : ((I.card:ℝ)+1)*a = ε/2 := mul_div_cancel₀ _ (by positivity)
    nlinarith
  have hh : |s.view F (f p) d u - s.view F (f p) d l| ≤ ε/2 := by
    apply avg_bounds
    intro j
    apply close
    intro i hi
    simpa only [Pi.mul_apply,u,ite_eq_left hi,dist_self] using hρ
  exact (abs_sub_le _ (s.view F (f p) d u) _).trans
    ((add_le_add ((hs _ ht d k u fun _ hi => (ite_eq_right hi).symm).trans hb) hh).trans
      (by linarith))

end Katznelson.Eleven.Refreshing
end
