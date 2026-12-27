module
public import Revision.XJSmall

/-! A rejected graph pair remains rejected under joint perturbations near the identity. -/
@[expose] public section
noncomputable section
namespace Katznelson.JointContinuity
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X]
variable {F : H → X → ℝ}

variable [CompactSpace H] [CompactSpace X]
variable [Group H] [SeparatelyContinuousMul H]

theorem near (hF : ∀ s, Continuous (F s)) (hF' : ∀ x, Continuous fun s => F s x)
    {x y : X} (hd : 1 < dist (F 1 x) (F 1 y)) :
    ∃ (s : H) (V : Set (H × X × X)), IsOpen V ∧ (1,x,y) ∈ V ∧
      ∀ p ∈ V, F (s*p.1) p.2.1 ≠ F s p.2.2 := by
  let G (s : H) (z : X × X) := dist (F s z.1) (F s z.2)
  let U := {s | 1 < G s (x,y)}
  obtain ⟨W,D,hW,ho,⟨s,hs⟩,hp⟩ := small (F:=G)
    (fun _ => ((hF _).comp continuous_fst).dist ((hF _).comp continuous_snd))
    (fun _ => (hF' _).dist (hF' _)) (U:=U)
    (isOpen_lt continuous_const ((hF' x).dist (hF' y))) ⟨1,hd⟩
    (by norm_num : (1/4 : ℝ) < 1/2)
  let A := {p : H × X × X | s*p.1 ∈ W}
  let B := {p : H × X × X | 1/2 < dist (F (s*p.1) x) (F s p.2.2)}
  let C (t : H) := {p : H × X × X | dist (F t x) (F t p.2.1) < 1/4}
  have hA : IsOpen A := ho.preimage ((continuous_const_mul s).comp continuous_fst)
  have hB : IsOpen B := isOpen_lt continuous_const
    (((hF' x).comp ((continuous_const_mul s).comp continuous_fst)).dist
      ((hF s).comp (continuous_snd.comp continuous_snd)))
  have hC (t : H) : IsOpen (C t) := isOpen_lt
    (continuous_const.dist ((hF t).comp (continuous_fst.comp continuous_snd))) continuous_const
  refine ⟨s,A ∩ B ∩ ⋂ t ∈ D, C t,(hA.inter hB).inter
    (isOpen_biInter_finset fun t _ => hC t),⟨⟨?_,?_⟩,?_⟩,?_⟩
  · change s*1 ∈ W
    rwa [mul_one]
  · change 1/2 < dist (F (s*1) x) (F s y)
    rw [mul_one]
    exact lt_trans (by norm_num : 1/2 < (1:ℝ)) (hW hs)
  · exact Set.mem_iInter.mpr fun t => Set.mem_iInter.mpr fun _ =>
      show dist (F t x) (F t x) < 1/4 by simp
  rintro p ⟨⟨ha,hb⟩,hc⟩ he
  change 1/2 < dist (F (s*p.1) x) (F s p.2.2) at hb
  rw [← he] at hb
  exact hb.not_ge (hp _ ha (x,p.2.1) fun t ht =>
    le_of_lt (Set.mem_iInter.mp (Set.mem_iInter.mp hc t) ht))


end Katznelson.JointContinuity
end
