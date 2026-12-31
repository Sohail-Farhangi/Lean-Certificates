module

public import PMix.GatherCells
public import PMix.TrueReverse

/-! # Floor events read from a label and a normalized height -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}



open PMix.Cuts

variable {S : Set (Fin (n+2) × ℝ)}

def picked (p : ℕ) (S : Set (Fin (n+2) × ℝ)) (I : Fin (n+2)) :=
  (range (P.clock p I)).filter fun (u : ℕ) ↦ (I,(total (height A h ω p))⁻¹*(u:ℝ)) ∈ S

def hits (p : ℕ) (S : Set (Fin (n+2) × ℝ)) :=
  ⋃ I, ⋃ u ∈ P.picked p S I, (P.level p).floorSet I u

theorem hits_meas (p : ℕ) (S : Set (Fin (n+2) × ℝ)) : MeasurableSet (P.hits p S) :=
  MeasurableSet.iUnion fun _ ↦ Finset.measurableSet_biUnion _ fun _ hu ↦
    (P.level p).floor_meas (mem_range.mp (mem_filter.mp hu).1)

theorem hits_inside (p : ℕ) (S : Set (Fin (n+2) × ℝ)) : P.hits p S ⊆ Set.Ico 0 1 := by
  refine Set.iUnion_subset fun I ↦ Set.iUnion₂_subset fun u _ ↦ ?_
  have hh := (P.level p).path.level_base (even_valid _) (P.level p).cut I u
  rwa [base,P.norm.2] at hh


theorem hits_at {y : ℝ} (hu : u < P.clock p I) (hy : y ∈ (P.level p).floorSet I u) :
    y ∈ P.hits p S ↔ (I,(total (height A h ω p))⁻¹*(u:ℝ)) ∈ S := by
  constructor
  · intro he
    obtain ⟨J,hj⟩ := Set.mem_iUnion.mp he
    obtain ⟨v,hv,hb'⟩ := Set.mem_iUnion₂.mp hj
    have ht := mem_range.mp (mem_filter.mp hv).1
    obtain ⟨rfl,rfl⟩ := P.parts.unique p I u J v hu ht y hy hb'
    exact (mem_filter.mp hv).2
  exact fun h ↦ Set.mem_iUnion.mpr ⟨I,Set.mem_iUnion₂.mpr ⟨u,
    mem_filter.mpr ⟨mem_range.mpr hu,h⟩,hy⟩⟩

theorem hits_name (p : ℕ) (S : Set (Fin (n+2) × ℝ)) :
    (P.level p).Names (flag (P.hits p S)) := by
  intro I u hu y hy z hz
  simp only [flag,Set.indicator,P.hits_at (S:=S) hu hy,P.hits_at (S:=S) hu hz]

end PMix.Reversal.Chain
