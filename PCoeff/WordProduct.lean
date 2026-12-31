module

public import PCoeff.WordSum

/-! # Factorization over independent words -/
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

def rectangle (E : Set (Word ι m)) (F : Set (Word ι n)) (p : ℝ)
    (w : Word ι m × Word ι n) := G.term E p w.1 * G.term F p w.2

theorem rect_sums (hp : p ∈ Icc G.a G.b) :
    Summable (G.rectangle E F p) :=
  (G.sums hp E).mul_of_nonneg (G.sums hp F) (G.term_nn E p) (G.term_nn F p)

theorem rect_sum (hp : p ∈ Icc G.a G.b) :
    (∑' w, G.rectangle E F p w) = G.mass E p * G.mass F p :=
  ((G.sums hp E).tsum_mul_tsum (G.sums hp F) (G.rect_sums hp)).symm

theorem mass_lower (hp : p ∈ Icc G.a G.b)
    (h : ∀ u ∈ E, ∀ v ∈ F, Fin.append u v ∈ J) :
    G.mass E p * G.mass F p ≤ G.mass J p := by
  let e := Fin.appendEquiv (α := ι) m n
  rw [← G.rect_sum hp,mass,← e.tsum_eq]
  apply (G.rect_sums hp).tsum_le_tsum _ (e.summable_iff.mpr (G.sums hp J))
  rintro ⟨u,v⟩
  change G.term E p u * G.term F p v ≤ G.term J p (Fin.append u v)
  by_cases he : u ∈ E
  · by_cases hf : v ∈ F
    · simp only [term,indicator_of_mem he,indicator_of_mem hf,indicator_of_mem (h u he v hf)]
      exact G.wt_lower hp.1 u v
    rw [show G.term F p v = 0 from indicator_of_notMem hf _,mul_zero]
    exact G.term_nn _ _ _
  rw [show G.term E p u = 0 from indicator_of_notMem he _,zero_mul]
  exact G.term_nn _ _ _

end Gauge
end Pressure
end PMix.Fixed
