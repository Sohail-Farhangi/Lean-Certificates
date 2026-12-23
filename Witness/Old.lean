module
public import Witness.Joint
/-! Old events may be specified modulo the null exceptional set.
Every restriction on the next column has the expected mass there. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory Set
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {T : ℕ → Tile} {B : Plan C} {ε : ℕ → ℝ} {η : ℝ}

def Reads (B : Plan C) (j : ℕ) (f : Point X → ℂ) : Prop :=
  ∀ ⦃x y⦄, B.obs j x = B.obs j y → f x = f y

theorem Reads.higher {j k : ℕ} {f : Point X → ℂ} (hf : B.Reads j f)
    (hk : j ≤ k) : B.Reads k f := by
  intro x y h
  obtain ⟨hl,he⟩ := Prod.mk.inj h
  exact hf (Prod.ext (B.lower hk hl) he)

theorem reads_meas {j : ℕ} {f : Point X → ℂ} (hf : B.Reads j f) : Measurable f := by
  intro S _
  have h : f ⁻¹' S = B.obs j ⁻¹' (B.obs j '' (f ⁻¹' S)) := by
    ext x
    exact ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨y,hy,he⟩ => by
      change f x ∈ S
      rw [← hf he]
      exact hy⟩
  exact B.obs_exhausts.meas ⟨j,_,h⟩

def Old (B : Plan C) (j : ℕ) (A : Set (Point X)) : Prop :=
  ∀ ⦃x y⦄, B.regular x.1 → B.regular y.1 → B.obs j x = B.obs j y → x ∈ A → y ∈ A

theorem ae_live (B : Plan C) (h : SpaceRoom C T ε η) :
    ∀ᵐ p ∂C.law, B.regular p.1 := (B.good_both h).mono fun _ h => h.1

theorem Old.mass {j : ℕ} {A : Set (Point X)} (ho : B.Old j A)
    (h : SpaceRoom C T ε η) {I : Finset ℕ} (hi : I ⊆ Finset.range (C.radix j)) :
    C.law.real (C.col j I ∩ A) = C.weight j I * C.law.real A := by
  let D := C.test j '' (A ∩ {p | B.regular p.1})
  have he : A =ᵐ[C.law] C.test j ⁻¹' D := by
    filter_upwards [B.ae_live h] with x hx

    apply propext
    constructor
    · exact fun ha => ⟨x,⟨ha,hx⟩,rfl⟩
    · rintro ⟨y,⟨hy,hr⟩,he⟩
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      exact ho hr hx (Prod.ext (congrArg (B.A j).read h1) h2) hy
  rw [measureReal_congr he]
  apply Eq.trans _ (C.factor_col hi D)
  exact measureReal_congr (he.mono fun _ e => propext (and_congr Iff.rfl (iff_of_eq e)))
end Witness.Tower.Plan
