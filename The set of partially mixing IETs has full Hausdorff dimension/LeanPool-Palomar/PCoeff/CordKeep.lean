module

public import PCoeff.CordBlock

/-! # Consecutiveness away from cuts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

namespace Cord
variable {g h m n : Fin k} {D E W A₁ A₂ : List (Fin k)}
variable {d₀ d₁ : Fin k → Fin k → Prop}


theorem stayPair (hn : W.Nodup) (hf : ∀ a, a ∈ W)
    (hs : W = A++U++B) (ht : D = E++U++V) (hd : D.Nodup)
    (ha : i ∈ U) (hb : ¬ Terminal U i) (h : After W i j) : After D i j := by
  obtain ⟨L,R,rfl,_⟩ := List.eq_append_cons_of_mem ha
  cases R with
  | nil => exact (hb ⟨L,rfl⟩).elim
  | cons o R =>
    have he : W = (A++L)++i::o::(R++B) := by simp [hs]
    have hg : D = (E++L)++i::o::(R++V) := by simp [ht]
    rw [he] at hn hf h
    obtain ⟨Q,hj⟩ := adjacent hn hf h
    rw [(List.cons.inj hj).1.symm,hg]
    exact nextOf (by rwa [← hg])

theorem still (hn : W.Nodup) (hf : ∀ a, a ∈ W)
    (hs : W = A++U++B) (ht : D = E++U++V) (hd : D.Nodup)
    (hu : Terminal U w) (ha : i ∈ U) (hb : i ≠ w) (h : After W i j) :
    After D i j :=
  stayPair hn hf hs ht hd ha (fun h ↦ hb (Defect.Riding.Ports.last_unique h hu)) h

theorem keepSuffix (hn : W.Nodup) (hf : ∀ a, a ∈ W)
    (hs : W = A++U) (ht : D = E++U++V) (hd : D.Nodup)
    (ha : i ∈ U) (h : After W i j) : After D i j := by
  refine stayPair hn hf (B:=[]) (by simpa using hs) ht hd ha ?_ h
  rintro ⟨L,rfl⟩
  exact Defect.Riding.Ports.no_next hn hf ⟨A++L,by simp [hs]⟩ h

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
