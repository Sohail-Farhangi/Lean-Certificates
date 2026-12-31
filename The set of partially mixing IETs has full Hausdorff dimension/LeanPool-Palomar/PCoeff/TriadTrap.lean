module

public import PCoeff.TriadTight

/-! # Forcing two adjacent triples to exhaust their component -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Triad
open PMix.Sectors
open scoped Classical
variable {X Γ : Type*} {g : Γ → X → X} {U V W : Set X} {a b c x y z : X}
  {e f : Equiv.Perm X} {n : ℕ}


theorem trapped (hn : Tight g x) (hu : U ∈ patches g 3) (hv : V ∈ patches g 3)
    (hz : z ∈ cluster (patches g 3) x) (h₁ : z ∈ U) (h₂ : z ∈ V)
    (hw : W ∈ patches g 3) (hy : y ∈ W) (hy' : y ∉ U ∪ V)
    (ha : a ∈ W) (ha' : a ∈ U) : a ∈ V := by
  have ha₀ := chain hz (step hu h₁ ha')
  obtain ⟨b,hb,hb',hb₀⟩ := another hn hu hw ha₀ ha' ha hy
    (fun h ↦ hy' (.inl h))
  by_contra hn'
  have hk : b ∈ V := by_contra fun h ↦ hb₀ (one_new hn hv hu hz h₂ h₁ hb h ha' hn')
  have hl := one_new hn hv hw (chain hz (step hu h₁ hb)) hk hb' ha hn' hy
    (fun h ↦ hy' (.inr h))
  exact hy' (.inl (hl ▸ ha'))

theorem no_exit (hm : Moves g) (hn : Tight g x) (hu : U ∈ patches g 3)
    (hv : V ∈ patches g 3) (hz : z ∈ cluster (patches g 3) x) (h₁ : z ∈ U) (h₂ : z ∈ V)
    (huv : U ≠ V) (hw : W ∈ patches g 3) (ha : a ∈ W) (ha' : a ∈ U) :
    W ⊆ U ∪ V := by
  intro y hy
  by_contra he
  apply huv
  refine eq_of_subset_of_ncard_le ?_ (le_of_eq (hv.2.2.trans hu.2.2.symm)) hv.2.1
  intro b hb
  obtain ⟨e,he',he₁,_,he₂⟩ := act_in hu ha' hb
  have h₃ : y ∈ e '' W := ⟨y,hy,he₂ y (fun h ↦ he (.inl h))⟩
  exact trapped hn hu hv hz h₁ h₂ (he'.patch hm hw) h₃ he ⟨a,ha,he₁⟩ hb

end Triad

end PMix.Fixed
