module

public import PCoeff.MosaicInitialMass

/-! # Initial hypotheses before the first promotion -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}


theorem Rail.prefix (h : Rail p w) (ht : p.top = L++[w]) (i : Fin k) :
    i ∈ L ↔ i ≠ w := by
  have hn := h.ok.1
  have hf := (h.ok.2.2 i).1
  rw [ht] at hn hf
  exact ⟨fun hi he ↦ hn.disjoint hi (by simp [he]),fun hi ↦
    (List.mem_append.mp hf).resolve_right (by simpa using hi)⟩

theorem Rail.initial_ready (h : Rail p w) (ht : p.top = L++[w])
    (hx : ∀ i, 0 < x i) (hm : 0 < m)
    (hd : d = m * period p w x) (hD : 2*d ≤ x w) :
    Prepared p w x (laps w m) d L := by
  have hu : 0 ≤ period p w x := position_nonneg _ _ hx
  have he : period p w x ≤ d := by
    rw [hd]; exact le_mul_of_one_le_left hu (by exact_mod_cast (show 1 ≤ m from hm))
  have hv := hu.trans he
  refine ⟨hx,hv,hD,fun i hi ↦ (h.small hx ((h.prefix ht _).mp hi)).trans he,?_,?_⟩
  · intro i _
    have hw : d ≤ x w := by linarith
    rw [quiet,h.gate_loss hx hm hd hw,h.gate_loss hx hm hd hw]
  · intro i hi
    rw [h.prefix ht] at hi
    rwa [not_ne_iff.mp hi]

end Mosaic

end PMix.Fixed
