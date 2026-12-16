module
public import Katznelson.ListMesh
public import Katznelson.ListExchange

/-! Choose the tolerance for all pre-existing walks by a finite minimum and the sample list by the Haar spacer lemma. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

def Targets (t : ℕ) (r δ : ℝ) : Prop :=
  ∀ i < t, ∀ j < q i, ∀ (g : ℕ → Gate) (h : ℕ → Spin) (v v' : Spin),
    dist v v' < 2*δ → dist (walk (t-i) g h v) (walk (t-i) g h v') <
      share (share (r/2) i) j

theorem choose_mesh (t : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ 2*δ ≤ r/2 ∧ Targets t r δ := by
  classical
  have hp (w : Wing t) : 0 < share (share (r/2) w.1) w.2 := by unfold share; positivity
  choose d hd hg using fun w : Wing t => control (t-w.1) _ (hp w)
  let S := insert (r/2) (univ.image d)
  have hn : S.Nonempty := insert_nonempty _ _
  have hm : 0 < S.min' hn := by
    rcases mem_insert.mp (S.min'_mem hn) with he|he
    · rw [he]; positivity
    obtain ⟨w,_,hw⟩ := mem_image.mp he
    rw [← hw]
    exact hd w
  refine ⟨S.min' hn/2,by positivity,?_,?_⟩
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact min'_le S _ (mem_insert_self ..)
  intro i hi j hj g f x y h
  let w : Wing t := ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  apply hg w g f
  have he : S.min' hn ≤ d w := min'_le S _ (mem_insert_of_mem (mem_image_of_mem d (mem_univ _)))
  linarith

structure Mesh (t : ℕ) where
  m : ℕ
  f : Fin m → Spin
  pos : 0 < m
  α : ℝ
  δ : ℝ
  r : ℝ
  ha : 0 < α
  hd : 0 < δ
  hr : 0 < r
  budget : (window t).card * costAt t α ≤ rate t
  scale : 2*δ ≤ r/2
  targets : Targets t r δ
  law : Spacer.Coupled Spacer.law f δ α
  safe : Spacer.law.real (Pairing.tube (4*r)) < α

theorem possible (t : ℕ) : Nonempty (Mesh t) := by
  obtain ⟨α,ha,hb⟩ := choose_error t
  obtain ⟨u,hu,hs⟩ := Pairing.small α ha
  obtain ⟨δ,hd,hc,ht⟩ := choose_mesh t (u/4) (by positivity)
  obtain ⟨m,f,hm,hf⟩ := Spacer.spacer hd ha
  exact ⟨⟨m,_,by omega,α,δ,u/4,ha,hd,by positivity,hb,hc,ht,hf.2.2 0,by
    rwa [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]⟩⟩

end Katznelson.Refresh
end
