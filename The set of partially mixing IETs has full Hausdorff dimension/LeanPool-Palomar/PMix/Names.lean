module

public import PMix.BadBase
public import PMix.DenseColumn

/-! # Return-section clock and finite names on the original interval -/
@[expose] public section
noncomputable section
open PMix.Rauzy PMix.Wedge PMix.Window PMix.Cuts MeasureTheory Finset
open scoped Classical
namespace PMix.Reversal.Stage

variable {n : ℕ} {x g : Row (n+2)} {σ : ℝ} (U : Stage x g σ)

def Names (f : ℝ → ℝ) :=
  ∀ i u, u < U.time i → ∀ y ∈ U.floorSet i u, ∀ z ∈ U.floorSet i u, f y = f z

theorem name_clock {f : ℝ → ℝ} (h : U.Names f) :
    Cuts.Clock (reversal (n+1)) U.width U.time (exchange (evenOrder n) x) f := by
  rw [← even_iet]
  refine ⟨U.path.valid (even_valid _),U.positive,itinerary_pos _,?_,?_⟩
  · exact fun _ _ hu ↦ (U.path.excursion (even_valid _) U.cut hu).arrival
  exact fun i t ht u hu a ha ↦ h i a ha _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩

theorem inside_unit (hx : Normalized x) (y : ℝ)
    (hy : Cuts.Clock.Inside (reversal (n+1)) U.width U.time (exchange (evenOrder n) x) y) :
    y ∈ Set.Ico (0:ℝ) 1 := by
  rw [← even_iet] at hy
  obtain ⟨i,t,ht,a,_,rfl⟩ := hy
  have he := U.path.level_base (even_valid _) U.cut i a
  rw [base,hx.2] at he
  exact he ⟨t,ht,rfl⟩

theorem gap {D : ℕ} (h : ∀ i, D ≤ U.time i) :
    Gap (exchange (evenOrder n) x) (base U.width) D := by
  rw [← even_iet]
  intro t ht m hm hl
  obtain ⟨i,hi⟩ := (U.path.valid (even_valid _)).top_cover ht
  exact (U.path.tower (even_valid _) U.cut hi).1.2.2.2.2 m hm (hl.trans_le (h i))

theorem bottom_only {i u} (hu : u < U.time i) {t : ℝ}
    (ht : t ∈ U.floorSet i u) (hb : t ∈ base U.width) : u = 0 := by
  obtain ⟨t,ht,rfl⟩ := ht
  exact Nat.eq_zero_of_not_pos fun hh ↦
    (U.path.tower (even_valid _) U.cut ht).1.2.2.2.2 u hh hu hb

theorem bottom_in (i : Fin (n+2)) : U.floorSet i 0 ⊆ base U.width := by
  have hp := U.path.valid (even_valid _)
  rw [floorSet,level_zero]
  exact piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) U.positive i

end PMix.Reversal.Stage
