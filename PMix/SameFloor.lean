module

public import PMix.Names
public import PMix.ChainFactors

/-! # Constancy of old names on all finer floors -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Cuts
open MeasureTheory Filter
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



theorem same (hp : p ≤ q) (hu : u < P.clock q J) {y z : ℝ}
    (hy : y ∈ (P.level q).floorSet J u) (hz : z ∈ (P.level q).floorSet J u) :
    ∃ I a, a < P.clock p I ∧ y ∈ (P.level p).floorSet I a ∧
      z ∈ (P.level p).floorSet I a := by
  obtain ⟨w,L,hw,ht,_,hs⟩ := P.parts.span p q hp J u hu
  have ha : u-w < P.parts.h p L := by omega
  have hh := hs _ ha
  rw [Nat.add_sub_of_le hw] at hh
  exact ⟨L,u-w,ha,hh hy,hh hz⟩

theorem later_names (hp : p ≤ q) {f : ℝ → ℝ} (hf : (P.level p).Names f) :
    (P.level q).Names f := by
  intro J u hu y hy z hz
  obtain ⟨I,a,ha,hy,hz⟩ := P.same hp hu hy hz
  exact hf I a ha y hy z hz

theorem start_name (ha : a < P.clock p I) :
    (P.level p).Names (((P.level p).floorSet I a).indicator (fun _ ↦ (1:ℝ))) := by
  intro J u hu y hy z hz
  by_cases h : (J,u) = (I,a)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [Set.indicator_of_mem hy,Set.indicator_of_mem hz]
  have hd := (P.level p).path.level_disjoint (even_valid _) (P.level p).cut hu ha h
  have h₁ := Set.disjoint_left.mp hd hy
  have h₂ := Set.disjoint_left.mp hd hz
  exact (Set.indicator_of_notMem h₁ _).trans (Set.indicator_of_notMem h₂ _).symm

end PMix.Reversal.Chain
