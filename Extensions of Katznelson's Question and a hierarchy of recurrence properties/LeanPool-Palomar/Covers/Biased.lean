module
public import Covers.Certain
public import Covers.Coin

/-! Continuous probability update. The sign acts only on the covariance, and fixes every point mass. -/
@[expose] public section
noncomputable section
namespace Katznelson.Belief
open Set Filter Topology Function TopologicalSpace Routing

namespace Law
variable {S : Set Profile}

abbrev Coin := {s : ℝ // |s| ≤ 1}

def biased (μ : Law S) (D : Event) (s : Coin) : Law S :=
  ⟨μ.value D s, certify (fun C => (μ.tilt_bounds D s.property C).1)
    (by simp [value,cov,μ.mass_top])
    (fun C h => by
      have h1 : μ.mass C = 0 := μ.property.2.2.1 C h
      obtain ⟨a,b⟩ := μ.tilt_bounds D s.property C
      rw [h1,mul_zero] at b
      exact le_antisymm b a)
    (fun C E => by
      unfold value cov
      have h := μ.split (C ⊓ D) E
      rw [inf_right_comm C D E,inf_right_comm C D Eᶜ] at h
      rw [μ.split C E,h]; ring)⟩

theorem biased_cont (D : Event) :
    Continuous (fun x : Law S × Coin => x.1.biased D x.2) :=
  (continuous_pi fun C => ((eval C).comp continuous_fst).add
    (continuous_snd.subtype_val.mul (((eval (C ⊓ D)).comp continuous_fst).sub
      (((eval C).comp continuous_fst).mul ((eval D).comp continuous_fst))))).subtype_mk _

theorem unmoved (p : S) (C D : Event) : (point p).cov C D = 0 := by
  change hit p.val (C ⊓ D) - hit p.val C * hit p.val D = 0
  by_cases h : p.val ∈ D
  · rw [hit_yes h,mul_one,sub_eq_zero]
    have h' : p.val ∈ C ⊓ D ↔ p.val ∈ C := and_iff_left h
    unfold hit; split_ifs <;> tauto
  rw [hit_no h,hit_no (show p.val ∉ C ⊓ D from fun he => h he.2),mul_zero,sub_zero]

@[simp] theorem biased_point (p : S) (D : Event) (s : Coin) :
    (point p).biased D s = point p := by
  apply Subtype.ext
  funext C
  change (point p).value D s C = (point p).mass C
  rw [value,unmoved,mul_zero,add_zero]

instance coinCompact : CompactSpace Coin :=
  (isCompact_iff_compactSpace (s:={x : ℝ | |x| ≤ 1})).mp
    (by
      rw [show {x : ℝ | |x| ≤ 1} = Icc (-1) 1 by ext; simp only [mem_ofPred,mem_Icc,abs_le]]
      exact isCompact_Icc)

instance coinPoint : Inhabited Coin := ⟨⟨0,by norm_num⟩⟩

end Law

end Katznelson.Belief
end
