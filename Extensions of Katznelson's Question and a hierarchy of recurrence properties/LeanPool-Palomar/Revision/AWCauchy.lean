module
public import Revision.AWFault

/-! Conclusion of the induction and passage from the two-interval Cauchy criterion to ordinary convergence. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
variable {Z : Process} {M : Mean Key}

theorem cauchy_aux (l : Track Z) (d : ℕ)
    (h : ∀ u ∈ l, ∀ x, (u.1 x).natDegree ≤ d) : CauchyTest M (evaluate l) := by
  by_contra hn
  let F := support (normalized l)
  have hf : F ∈ Fault Z := by
    refine ⟨Or.inl rfl,finite_support _,norms _,M,normalized l,fit_self _,?_⟩
    rwa [norm_eval]
  have hd : Small d F := by
    intro q hq
    rcases support_cases hq with rfl|⟨a,ha,rfl⟩
    · exact Near.refl _ _
    exact centered_small _ (h _ ha)
  exact descent (R:=Fault Z) (fun _ => nontrivial) (fun _ => again) hf hd

theorem convergence {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (f : ℤ → H)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ b c : ℤ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      dist ((shift b (block m)).avg f) ((shift c (block n)).avg f) < ε) :
    ∃ L, Ordinary f L := by
  let g (m : ℕ) := (shift 0 (block m)).avg f
  have hc : CauchySeq g := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := hs ε he
    exact ⟨N,fun _ hi _ hj => hN _ _ _ _ hi hj⟩
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := hs (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop N,Metric.tendsto_nhds.mp hL _ (half_pos he)] with m hm hm' b
  have ht := hN b 0 m m hm hm
  rw [shift_avg] at ht
  simp only [add_comm _ b] at ht
  exact (dist_triangle _ (g m) _).trans ((add_le_add ht.le hm'.le).trans_eq (add_halves ε))

theorem disk_converges (l : Track Z) (d : ℕ)
    (h : ∀ u ∈ l, ∀ k, (u.1 k).natDegree ≤ d) (x : Key) :
    ∃ L, Ordinary (fun n => (evaluate l n x).vec) L := by
  apply convergence
  intro ε he
  obtain ⟨N,hN⟩ := cauchy_aux (M:=Mean.delta x) l d h ((ε/2)^2) (by positivity)
  refine ⟨N,fun b c m n hm hn => ?_⟩
  have ht := hN b c m n hm hn
  let a := shift b (block m)
  let e := shift c (block n)
  let f (t : ℤ) := evaluate l t x
  change ⟪(Disk.gap (Disk.blend a f) (Disk.blend e f)).vec,
    (Disk.gap (Disk.blend a f) (Disk.blend e f)).vec⟫ < _ at ht
  rw [real_inner_self_eq_norm_sq,Disk.gap_vec,Disk.blend_vec,Disk.blend_vec,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),← dist_eq_norm] at ht
  change dist (a.avg (fun n => (f n).vec)) (e.avg (fun n => (f n).vec)) < ε
  nlinarith

end Walsh

end Katznelson.Lifting.Averaging
end
