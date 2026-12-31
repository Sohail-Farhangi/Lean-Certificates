module

public import PCoeff.Triple

/-! # The two side weights for a fixed central word -/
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

variable {l : ℕ}


variable {E F : Set (Word ι (m+n+l))} {c : Word ι n}

def bill (E : Set (Word ι (m+n+l))) (c : Word ι n) (p : ℝ) (v : Word ι l) :=
  G.wt p v * G.mass (fibre (m:=m) E c v) p

def cost (E : Set (Word ι (m+n+l))) (c : Word ι n) (p : ℝ) :=
  ∑' v : Word ι l, G.bill (m:=m) E c p v

theorem bill_nn (E : Set (Word ι (m+n+l))) (c : Word ι n) (p : ℝ) (v : Word ι l) :
    0 ≤ G.bill (m:=m) E c p v := mul_nonneg (G.wt_pos _ _).le (G.mass_nn _ _)

theorem bill_sum (hp : p ∈ Icc G.a G.b) (E : Set (Word ι (m+n+l))) (c : Word ι n) :
    Summable (G.bill (m:=m) (l:=l) E c p) := by
  refine .of_nonneg_of_le (G.bill_nn _ _ _) ?_
    ((G.all_summable hp l).mul_right (G.mass (Set.univ : Set (Word ι m)) p))
  exact fun v ↦ mul_le_mul_of_nonneg_left (G.mass_subset hp (Set.subset_univ _))
    (G.wt_pos _ _).le

end Gauge
end Pressure
end PMix.Fixed
