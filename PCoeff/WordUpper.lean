module

public import PCoeff.WordProduct

/-! # Upper concatenation bound for arbitrary subsets -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Gauge
open Real
open scoped Classical
variable {ι : Type*} (G : Gauge ι) {p q : ℝ} {m n : ℕ}


variable {E : Set (Word ι m)} {F : Set (Word ι n)} {J : Set (Word ι (m+n))}

theorem mass_upper (hp : p ∈ Icc G.a G.b)
    (h : ∀ u v, Fin.append u v ∈ J → u ∈ E ∧ v ∈ F) :
    G.mass J p ≤ G.K * G.mass E p * G.mass F p := by
  let e := Fin.appendEquiv (α := ι) m n
  rw [mul_assoc,← G.rect_sum hp,mass,← e.tsum_eq,← tsum_mul_left]
  apply (e.summable_iff.mpr (G.sums hp J)).tsum_le_tsum _ ((G.rect_sums hp).mul_left G.K)
  rintro ⟨u,v⟩
  change G.term J p (Fin.append u v) ≤ G.K * (G.term E p u * G.term F p v)
  by_cases he : Fin.append u v ∈ J
  · obtain ⟨hu,hv⟩ := h u v he
    simp only [term,indicator_of_mem he,indicator_of_mem hu,indicator_of_mem hv]
    exact G.wt_upper hp u v
  rw [show G.term J p (Fin.append u v) = 0 from indicator_of_notMem he _]
  exact mul_nonneg (zero_le_one.trans G.K_ge) (mul_nonneg (G.term_nn _ _ _) (G.term_nn _ _ _))

end Gauge
end Pressure
end PMix.Fixed
