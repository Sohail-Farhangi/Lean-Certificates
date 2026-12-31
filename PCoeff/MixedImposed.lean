module

public import PCoeff.MixedFrame

/-! # The blocks touching prescribed positions -/
@[expose] public section
noncomputable section
open PMix.Tree Finset
open scoped Classical
namespace PMix.Window.Mixed

variable {b m N i : ℕ}

theorem ev_untouched {ι : Type*} [Fintype ι] (P : Trials ι) {f : Schedule P}
    (hm : 0 < m) (hi : i+1 ≤ N) (hf : i ∉ chargedBlocks f b m N) (g : List ι → ℝ) :
    f.draw.ev (b+m*i) m g = P.ev (b+m*i) m g := by
  apply Trials.agree
  intro j hj ht
  exact f.free j ((untouched hm hi hf).2.2 j hj ht)

end PMix.Window.Mixed
