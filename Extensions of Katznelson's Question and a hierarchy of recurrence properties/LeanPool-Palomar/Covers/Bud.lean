module
public import Covers.Align

/-! Packed local input; zero continuation is a closed condition. -/
@[expose] public section
noncomputable section
namespace Katznelson.Iris
open Set Topology Filter Function Spin
open scoped Quaternion

abbrev Bud := {x : ℍ × ℝ // ‖x.1‖^2 + x.2^2 = 1 ∧ 0 ≤ x.2}

instance budPoint : Inhabited Bud := ⟨⟨(0,1),by simp⟩⟩
instance budCompact : CompactSpace Bud := by
  apply (isCompact_iff_compactSpace
    (s := {x : ℍ × ℝ | ‖x.1‖^2 + x.2^2 = 1 ∧ 0 ≤ x.2})).mp
  have hc : IsClosed {x : ℍ × ℝ | ‖x.1‖^2 + x.2^2 = 1 ∧ 0 ≤ x.2} :=
    (isClosed_eq ((continuous_fst.norm.pow 2).add (continuous_snd.pow 2)) continuous_const).inter
      (isClosed_le continuous_const continuous_snd)
  apply ((isCompact_closedBall (0:ℍ) 1).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).of_isClosed_subset hc
  rintro ⟨x,t⟩ ⟨h,hp⟩
  simp only [mem_prod,Metric.mem_closedBall,dist_zero_right,mem_Icc]
  change ‖x‖^2 + t^2 = 1 at h
  change 0 ≤ t at hp
  exact ⟨by nlinarith [sq_nonneg t],hp,by nlinarith [sq_nonneg ‖x‖]⟩

namespace Bud
variable (b : Bud)
def head := b.val.1
def tail := b.val.2

theorem rule : ‖b.head‖^2 + b.tail^2 = 1 := b.property.1

theorem positive : 0 ≤ b.tail := b.property.2

theorem head_cont : Continuous head := continuous_subtype_val.fst
theorem tail_cont : Continuous tail := continuous_subtype_val.snd

def blank : Bud := ⟨(0,1),by simp⟩

def act (m : Order) (a : ℤ) : Bud :=
  ⟨(R m a b.head,b.tail),by
    refine ⟨?_,b.positive⟩
    change ‖(twist m.val a).val * b.head‖^2 + b.tail^2 = _
    rw [norm_mul,Spin.norm,one_mul,b.rule]⟩

@[simp] theorem act_head (m : Order) (a : ℤ) : (b.act m a).head = R m a b.head := rfl
@[simp] theorem act_tail (m : Order) (a : ℤ) : (b.act m a).tail = b.tail := rfl

@[simp] theorem act_blank (m : Order) (a : ℤ) : blank.act m a = blank :=
  Subtype.ext (Prod.ext (R_zero _ _) rfl)

end Bud

end Katznelson.Iris
end
