module

public import NilBohr.HKMProjection
public import Mathlib.Tactic.Group

/-!
# Local rigidity in the kernel of the translation projection

The kernel consists locally of central vertical motions. Induct down
the lower central series, taking a commutator with the given minimal
translation. If the commutator is constant, its successive powers
are uniformly small because the motion itself is uniformly small.
A local chart then forces the commutator to be trivial.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face Topology Filter TopologicalSpace Motions
open scoped commutatorElement

variable {ι A : Type} [Fintype ι] [TopologicalSpace A] [AddCommGroup A]

theorem LocalChart.nss (L : LocalChart A ι) :
    ∃ W ∈ 𝓝 (0 : A), ∀ b : A, (∀ n : ℕ, n • b ∈ W) → b = 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (L.e.open_source.mem_nhds L.source)
  have h0 : L.e 0 = 0 := (congrFun L.agree _).symm.trans L.q.map_zero
  have h0' : L.e.symm 0 = 0 := by rw [← h0]; exact L.e.left_inv L.source
  have ht : 0 ∈ L.e.target := h0 ▸ L.e.map_source L.source
  have hl : L.e.symm ⁻¹' Metric.ball 0 (r/2) ∈ 𝓝 0 := by
    apply (L.e.continuousAt_symm ht).preimage_mem_nhds
    rw [h0']
    exact Metric.ball_mem_nhds _ (by positivity)
  refine ⟨_,inter_mem (L.e.open_target.mem_nhds ht) hl,?_⟩
  intro b hb
  let v := L.e.symm b
  have hv : L.q v = b := (congrFun L.agree _).trans (L.e.right_inv (by simpa using (hb 1).1))
  have hnorm (n : ℕ) : ‖L.e.symm (n • b)‖ < r / 2 := by
    simpa only [dist_zero_right] using Metric.mem_ball.mp (hb n).2
  have hvnorm : ‖v‖ < r/2 := by simpa [v] using hnorm 1
  have h (n : ℕ) : L.e.symm (n • b) = n • v := by
    induction n with
    | zero => simp [h0']
    | succ n ih =>
      rw [succ_nsmul v n,← ih]
      apply L.e.injOn (L.e.map_target (hb (n+1)).1)
      · apply hs
        rw [Metric.mem_ball,dist_zero_right]
        exact (norm_add_le _ _).trans_lt (by linarith [hnorm n])
      · rw [← L.agree,map_add,hv]
        have hq (i : ℕ) : L.q (L.e.symm (i • b)) = i • b :=
          (congrFun L.agree _).trans (L.e.right_inv (hb i).1)
        rw [hq,hq,succ_nsmul]
  by_cases he : v = 0
  · rw [← hv,he,map_zero]
  obtain ⟨n,hn⟩ := exists_nat_gt ((r / 2) / ‖v‖)
  have hn' := (div_lt_iff₀ (norm_pos_iff.mpr he)).mp hn
  have h' := hnorm n
  rw [h,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at h'
  linarith

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {d m : ℕ}
    {T : X ≃ₜ X} {H : FiniteOrder T d} {R : Y ≃ₜ Y} {π : X → Y}

namespace Motions

def time (H : FiniteOrder T d) : Motions H :=
  ofHomeo H T (map_layer H.minimal T T.continuous (fun _ => rfl))
    (map_layer H.minimal _ T.symm.continuous (fun x =>
      (T.symm_apply_apply x).trans (T.apply_symm_apply x).symm))

/-- Compact-open control implies uniform control of vertical displacements. -/
theorem displacement (H : FiniteOrder T d) (W : Set (FiberGroup H)) (hw : W ∈ 𝓝 0) :
    ∀ᶠ g : Motions H in 𝓝 1, ∀ x a, g x = act a x → a ∈ W := by
  obtain ⟨D,hD,hd,hnear⟩ := near_diagonal H W hw
  let j := fun p : Motions H × X => (p.2,p.1 p.2)
  have hj : Continuous j := continuous_snd.prodMk eval_cont
  have hsub : {(1 : Motions H)} ×ˢ univ ⊆ j ⁻¹' D := by
    rintro ⟨g,x⟩ ⟨(he : g = 1),_⟩
    subst g
    exact hd x
  obtain ⟨U,V,hU,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (hD.preimage hj) hsub
  filter_upwards [hU.mem_nhds (hu rfl)] with g hg
  intro x a he
  apply hnear x x a (hd x)
  rw [← he]
  exact h (show (g,x) ∈ U ×ˢ V from ⟨hg,hv trivial⟩)

end Motions


namespace TopFactor

variable (P : TopFactor H R π) (J : FiniteOrder R m)

theorem project_local (L : LocalChart (FiberGroup H) ι) :
    ∀ᶠ g in 𝓝 (1 : Motions H), P.project J g = 1 → ∃ a, central H a = g := by
  obtain ⟨W,hW,hsmall⟩ := L.nss
  have hsub : (fun p : FiberGroup H × FiberGroup H => p.1 - p.2) ⁻¹' W ∈ 𝓝 (0,0) :=
    (continuous_fst.sub continuous_snd).continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp hsub
  let t := time H
  let D := (⊤ : Subgroup (Motions H)).lowerCentralSeries
  have h (n : ℕ) : ∀ᶠ g in 𝓝 (1 : Motions H), g ∈ D (d-n) →
      P.project J g = 1 → ∃ a, central H a = g := by
    induction n with
    | zero =>
      filter_upwards with g hg _
      rw [Nat.sub_zero,show D d = ⊥ from lower_final H,Subgroup.mem_bot] at hg
      exact ⟨1,(map_one _).trans hg.symm⟩
    | succ n ih =>
      have hc : Continuous (fun g : Motions H => ⁅g,t⁆) := by
        simp only [commutatorElement_def]
        exact (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const)
      have hc' : Tendsto (fun g : Motions H => ⁅g,t⁆) (𝓝 1) (𝓝 1) :=
        by simpa only [commutatorElement_def,one_mul,inv_one,mul_one,mul_inv_cancel] using
          (hc.tendsto (1 : Motions H))
      filter_upwards [hc'.eventually ih,displacement H _ (inter_mem hU hV)] with g hg hs
      intro hD hπ
      have hmem : ⁅g,t⁆ ∈ D (d-n) := by
        by_cases hn : n < d
        · rw [show d-n = d-(n+1)+1 by omega]
          exact Subgroup.commutator_mem_commutator hD (Subgroup.mem_top t)
        · rw [show d-n = 0 by omega]
          exact Subgroup.mem_top _
      obtain ⟨a,ha⟩ := hg hmem (by simp [commutatorElement_def,hπ])
      have hcomm : g * t = central H a * (t * g) := by
        rw [ha,commutatorElement_def]
        group
      let x := Classical.arbitrary X
      have hf (z : X) : ∃ b : FiberGroup H, g z = act b z := by
        obtain ⟨b,hb⟩ := P.fiber (show π (g z) = π z by rw [← P.project_apply J,hπ]; rfl)
        exact ⟨b,hb.symm⟩
      obtain ⟨b,hb⟩ := hf x
      have hpow (j : ℕ) : g (T^[j] x) = act (j • a.toAdd + b) (T^[j] x) := by
        induction j with
        | zero => simpa using hb
        | succ j hj =>
          have he : g (T (T^[j] x)) = act a.toAdd (T (g (T^[j] x))) :=
            congrArg (fun k : Motions H => k (T^[j] x)) hcomm
          have heq (c : FiberGroup H) (x : X) : act c (T x) = T (act c x) := c.toMul.equiv x
          rw [iterate_succ_apply',he,hj,← heq]
          rw [← act_add,succ_nsmul,← add_assoc,add_comm a.toAdd (j • a.toAdd)]
      have hzero : a.toAdd = 0 := by
        apply hsmall
        intro j
        have hmem : (j • a.toAdd + b,b) ∈ U ×ˢ V :=
          ⟨(hs _ _ (hpow j)).1,(hs _ _ hb).2⟩
        simpa using (show j • a.toAdd + b - b ∈ W from hsub hmem)
      have htriv : a = 1 := congrArg Multiplicative.ofAdd hzero
      rw [htriv,map_one,one_mul] at hcomm
      have he : Semiconj g T T := fun z => congrArg (fun k : Motions H => k z) hcomm
      have hsame (z : X) : Face.Rel T d (g z) z := by
        obtain ⟨b,hb⟩ := hf z
        rw [hb]
        exact b.toMul.same _
      exact ⟨Multiplicative.ofAdd (Additive.ofMul (⟨g,g.cont,he,hsame⟩ : Vertical H)),
        Motions.ext fun _ => rfl⟩
  filter_upwards [h d] with g hg
  exact hg (by rw [Nat.sub_self]; exact Subgroup.mem_top _)

end TopFactor

end NilBohr.HKM
