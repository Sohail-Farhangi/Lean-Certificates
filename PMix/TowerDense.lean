module

public import PMix.TowerFloor

/-! # Dense floor tests exclude an eigenfrequency -/

@[expose] public section
noncomputable section
open Filter
open scoped InnerProductSpace
namespace PMix.Tower

variable {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℕ → H ≃ₗᵢ[ℂ] H} {ω : ℝ} {e : H}

theorem eq_zero_of_dense_floor {floors : Set H}
    (hd : Dense (Submodule.span ℂ floors : Set H)) (ho : ∀ f ∈ floors, ⟪e,f⟫_ℂ = 0) :
    e = 0 := by
  let L := innerSL ℂ e
  have hs : Submodule.span ℂ floors ≤ L.ker := Submodule.span_le.mpr fun _ hx ↦ ho _ hx
  have he : e ∈ L.ker := closure_minimal
    (show (Submodule.span ℂ floors : Set H) ⊆ L.ker from hs) L.isClosed_ker (hd e)
  exact inner_self_eq_zero.mp (show ⟪e,e⟫_ℂ = 0 from he)

variable [Fintype A]

/-- The choice of starting stage, the matrix rows and the tower
decompositions may all depend on the floor being tested. -/
structure FloorTest (A : Type*) [Fintype A] (U : ℕ → H ≃ₗᵢ[ℂ] H)
    (ω : ℝ) (bad : ℕ → Prop) (f : H) where
  p : ℕ
  K : ℕ
  τ : ℝ
  b : ℝ
  rows : ℕ → A → A → ℂ
  initial : AllRows rows p 1
  factors : Factors rows bad p K ω τ b
  expansions : ∀ᶠ n in atTop, Nonempty (FloorExpansion U ω f (rows n))

theorem EigenAt.eq_zero {bad : ℕ → Prop} {floors : Set H}
    (he : EigenAt U ω e) (hd : Dense (Submodule.span ℂ floors : Set H))
    (hc : Tendsto (fun n ↦ violations bad 0 n) atTop atTop)
    (ht : ∀ f ∈ floors, Nonempty (FloorTest A U ω bad f)) :
    e = 0 := by
  apply eq_zero_of_dense_floor hd
  intro f hf
  obtain ⟨T⟩ := ht f hf
  exact he.floor_orthogonal T.factors hc T.initial T.expansions

end PMix.Tower
