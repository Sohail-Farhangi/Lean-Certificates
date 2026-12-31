module

public import PCoeff.FabricEnds
public import PMix.SuspensionEquiv

/-! # Base interval parametrizations for both rows -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)


theorem into {Q : List (Fin k)} (hn : Q.Nodup) (hf : ∀ i, i ∈ Q)
    (p : Strip B.w) : position Q B.w p.val.1 + p.val.2 ∈ Ico 0 B.W :=
  piece_subset_base hn hf B.pos p.val.1
    ⟨le_add_of_nonneg_right p.property.1,add_lt_add_right p.property.2 _⟩

def side {Q : List (Fin k)} (hn : Q.Nodup) (hf : ∀ i, i ∈ Q) : Strip B.w ≃ Ico 0 B.W := by
  refine Equiv.ofBijective (fun p ↦ ⟨_,B.into hn hf p⟩) ⟨?_,?_⟩
  · intro p q he
    have he' : position Q B.w p.val.1 + p.val.2 = position Q B.w q.val.1 + q.val.2 :=
      congrArg Subtype.val he
    have hi := piece_unique B.pos (t:=position Q B.w p.val.1 + p.val.2)
      ⟨le_add_of_nonneg_right p.property.1,add_lt_add_right p.property.2 _⟩
      (by rw [he']; exact ⟨le_add_of_nonneg_right q.property.1,add_lt_add_right q.property.2 _⟩)
      (hf p.val.1) (hf q.val.1)
    rw [hi] at he'
    exact Subtype.ext (Prod.ext hi (add_left_cancel he'))
  intro t
  have ht : t.val ∈ Ico 0 (spanLen Q B.w) := by rw [spanLen_full hn hf]; exact t.property
  obtain ⟨i,_,hi⟩ := piece_exists hn ht
  have hv : t.val - position Q B.w i ∈ Ico 0 (B.w i) :=
    ⟨sub_nonneg.mpr hi.1,by linarith only [hi.2]⟩
  exact ⟨⟨(i,_),hv⟩,Subtype.ext (add_sub_cancel _ _)⟩

def top : Strip B.w ≃ Ico 0 B.W := B.side B.valid.1 (fun i ↦ (B.valid.2.2 i).1)
def bottom : Strip B.w ≃ Ico 0 B.W := B.side B.valid.2.1 (fun i ↦ (B.valid.2.2 i).2)

end Sheet

end Fabric

end PMix.Fixed
