module

public import PMix.Frame

/-! # Starting an affine-line test in a compact annulus -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge PMix.Tree
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {ι : Type*} [Fintype ι] {P : Dictionary ι}
  {A : ι → Square k} {δ κ : ℝ} {h : Row k} {S : Set ℝ}

def Apart (h : Row k) (S : Set ℝ) (κ : ℝ) :=
  ∀ t ∈ S, ∀ z, Grid z → κ ≤ ‖z - t • h‖

theorem Frame.annulus (Q : Frame P A δ) (hk : 0 < κ)
    (hh : Direction δ h) (hb : ∀ t ∈ S, ‖t • h‖ + 1 ≤ Q.K) (hs : Apart h S κ)
    (he : k * Q.η ≤ κ/2) (hu : 2 * (k:ℝ) ≤ Q.K * κ) : Q.Seed h S 0 := by
  refine ⟨hh,hb,?_⟩
  intro w _ t ht z hz hc
  let u := z ᵥ* (multiply A w)⁻¹
  have hr : u ᵥ* multiply A w = z := redo_vec _ (Q.adm w).unit
  have hg : Grid u := ((Q.lattice w) u).mp (by rwa [hr])
  rw [← hr] at hc
  have hv := (hs t ht _ hg).trans (hc.pull hh (Q.adm w) (Q.stretch w))
  rw [hr] at hv
  have hnn := mul_nonneg (Q.stretch w).pos.le ((hh.image (Q.adm w)).alt_nonneg z)
  apply le_of_mul_le_mul_right _ hk
  linarith only [he,hv,mul_le_mul_of_nonneg_right hu hnn]

end PMix.Window
