module

public import IET.ExtractionMeasurableBlock
public import IET.ExtractionMeasurableVisible

/-! # Selecting the first visible pair of simple factors -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Flags

variable {X K A B M : Type*} [MeasurableSpace X] [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M]
    {μ : Measure X} {S : X → X} {J : Regular X K}
    {s : X → K ≃+* K} {σ : K ≃+* K}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable [FiniteDimensional K A] [FiniteDimensional K B] [CharZero K]
    [IsProbabilityMeasure μ] {α : Motion s A} {β : Motion s B}
    {H : X → Submodule K (B →ₗ[K] A)} {ℓ : X → (B →ₗ[K] A) →ₗ[K] K} {c : X → K}

/-- The intersection after first filtering by the range and then by
the source in reverse order. -/
def window (H : X → Submodule K (B →ₗ[K] A)) (U V : X → Submodule K A)
    (W : X → Submodule K B) (x : X) :=
  (H x ⊓ block ⊤ (V x)) ⊓ block (W x) (U x)

theorem Line.pair (h : Line μ S J (motion α β) H ℓ c) (hS : Ergodic S μ) :
    ∃ (U V : X → Submodule K A) (W Z : X → Submodule K B),
      Piece μ S (act α) J.Good U V ∧ Piece μ S (act β) J.Good W Z ∧
      Line μ S J (motion α β) (window H U V W) ℓ c ∧
      (∀ᵐ x ∂μ, ∀ f ∈ window H U V W x, f ∈ block (Z x) (U x) → ℓ x f = 0) := by
  classical
  obtain ⟨F⟩ := full_flag hS J α
  obtain ⟨G⟩ := full_flag hS J β
  let P (i : ℕ) := Sees μ (fun x => H x ⊓ block ⊤ (F.stage i x)) ℓ
  have h0 : ¬ P 0 := by
    intro h'
    obtain ⟨x,f,hf,hn⟩ := (show ∀ᵐ x ∂μ, ∃ f ∈ H x ⊓ block ⊤ (F.stage 0 x),
      ℓ x f ≠ 0 from h').exists
    have hz : f = 0 := by
      rw [F.start] at hf
      exact LinearMap.ext (fun b => hf.2 b trivial)
    exact hn (by rw [hz,map_zero])
  have ht : P F.size := by
    filter_upwards [F.stop,h.nonzero] with x hx hz
    obtain ⟨f,hf,hn⟩ := hz
    refine ⟨f,⟨hf,?_⟩,hn⟩
    rw [hx]
    exact fun _ _ => trivial
  obtain ⟨i,hi,hp,hp'⟩ := switch (fun i => ¬P i) F.size h0 (not_not.mpr ht)
  have hA := F.piece i hi
  let U := F.stage i
  let V := F.stage (i+1)
  let Q (j : ℕ) := Sees μ (window H U V (G.stage j)) ℓ
  have hq₀ : Q 0 := by
    have hx : P (i+1) := not_not.mp hp'
    unfold P Sees at hx
    filter_upwards [hx] with x hx
    obtain ⟨f,hf,hn⟩ := hx
    refine ⟨f,⟨hf,?_⟩,hn⟩
    rw [G.start]
    intro b hb
    rw [show b = 0 from hb,map_zero]
    exact (U x).zero_mem
  have hq₁ : ¬ Q G.size := by
    intro hq
    apply hp
    unfold Q Sees at hq
    filter_upwards [G.stop,hq] with x hx hf
    obtain ⟨f,hf,hn⟩ := hf
    refine ⟨f,⟨hf.1.1,?_⟩,hn⟩
    have hm := hf.2
    rw [hx] at hm
    exact hm
  obtain ⟨j,hj,hq,hq'⟩ := switch Q G.size hq₀ hq₁
  have hB := G.piece j hj
  have hz := stable_inf h.stable (block_stable (stable_top μ S J β) hA.hi)
  have hlo := stable_inf hz (block_stable hB.lo hA.lo)
  have hhi := stable_inf hz (block_stable hB.hi hA.lo)
  refine ⟨U,V,G.stage j,G.stage (j+1),hA,hB,
    h.restrict hlo (.of_forall (fun _ => le_trans inf_le_left inf_le_left)) hq,?_⟩
  have hn := h.misses hS hhi (.of_forall (fun _ => le_trans inf_le_left inf_le_left)) hq'
  filter_upwards [hn] with x hx f hf hb
  exact hx f ⟨hf.1,hb⟩

end IET.Extraction
end
