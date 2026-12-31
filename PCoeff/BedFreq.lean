module

public import PCoeff.BedLong
public import PCoeff.BedHistory

/-! # Transferring periodic runs through the inserted target -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open PMix.Schedule Finset Real
open scoped Classical
namespace Beds
variable {L D : ℕ → ℕ} {C : ℕ} {δ : ℝ} {R : Set (ℕ × ℕ)} {q p : ℕ × ℕ} {i j m n : ℕ}

variable {β : Type} {Q : ℕ → ℕ} (b : β) (Y : ℤ → β)


def Frequent (Y : ℤ → β) (V : Set β) :=
  ∀ m : ℕ, ∃ B : ℕ, ∀ t : ℤ, ∃ j : ℕ, j+m ≤ B ∧
    ∃ v ∈ V, ∀ u : ℕ, u < m → Y (t+j+u) = v

def FrequentNat (f : ℕ → β) (V : Set β) :=
  ∀ m : ℕ, ∃ B : ℕ, ∀ t : ℕ, ∃ j : ℕ, j+m ≤ B ∧
    ∃ v ∈ V, ∀ u : ℕ, u < m → f (t+j+u) = v

variable (T : Layout (length Q) δ C D R) {V : Set β}
include T in
theorem freq_copy (hb : b ∈ V) (h : Frequent Y V) (f : ℕ → β) :
    FrequentNat (place b Y Q D R f) V := by
  intro m
  obtain ⟨B,hB⟩ := h m
  let i := B+m
  refine ⟨D i + 2*(C+3)*length Q i,fun t ↦ ?_⟩
  obtain ⟨q,hq,r,hr,he,ha,hd⟩ := long T i t
  have hu := high T.positive T.growth i
  have hi : B+m = i := rfl
  have hR (s : ℕ) (hs : s < length Q i) :
      place b Y Q D R f (r+s) = pattern b Y Q q (r+s-start D q) := by
    have hq' : OnRun (length Q) D R q (r+s) := ⟨hq,by omega,by omega⟩
    rw [place,insertions,at_of_run T _ hq']
    rfl
  by_cases hq₀ : q.2 = 0
  · obtain ⟨j,hj,v,hv,hw⟩ := hB ((r:ℤ)-start D q-Q q.1)
    refine ⟨r-t+j,by omega,v,hv,fun u hu ↦ ?_⟩
    rw [show t+(r-t+j)+u = r+(j+u) by omega,hR _ (by omega),pattern,ite_eq_left hq₀]
    exact (congrArg Y (by omega)).trans (hw u hu)
  refine ⟨r-t,by omega,b,hb,fun u hu ↦ ?_⟩
  rw [show t+(r-t)+u = r+u by omega,hR _ (by omega),pattern,ite_eq_right hq₀]

end Beds

end PMix.Fixed
