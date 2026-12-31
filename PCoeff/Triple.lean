module

public import PCoeff.Carry

/-! # Charging a centered word by its three factors -/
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


def triple (ι : Type*) (m n l : ℕ) : (Word ι n × Word ι l × Word ι m) ≃ Word ι (m+n+l) :=
  (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodComm _ _).trans
   ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr (Fin.appendEquiv _ _) (Equiv.refl _)).trans
    (Fin.appendEquiv _ _))))

theorem triple_eq (u : Word ι m) (c : Word ι n) (v : Word ι l) :
    triple ι m n l (c,v,u) = Fin.append (Fin.append u c) v := rfl

def fibre (E : Set (Word ι (m+n+l))) (c : Word ι n) (v : Word ι l) : Set (Word ι m) :=
  {u | Fin.append (Fin.append u c) v ∈ E}

theorem triple_term (hp : p ∈ Icc G.a G.b) (E : Set (Word ι (m+n+l)))
    (c : Word ι n) (v : Word ι l) (u : Word ι m) :
    G.term E p (triple ι m n l (c,v,u)) ≤
      G.K^2 * G.wt p c * G.wt p v * G.term (fibre E c v) p u := by
  rw [triple_eq]
  by_cases h : u ∈ fibre E c v
  · rw [term,term,indicator_of_mem h,indicator_of_mem (show Fin.append
      (Fin.append u c) v ∈ E from h)]
    refine (G.wt_upper hp _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (G.wt_upper hp u c) (G.wt_pos p v).le)
      (zero_le_one.trans G.K_ge)).trans_eq ?_
    ring
  rw [term,term,indicator_of_notMem h,indicator_of_notMem (show Fin.append
    (Fin.append u c) v ∉ E from h),mul_zero]

end Gauge
end Pressure
end PMix.Fixed
