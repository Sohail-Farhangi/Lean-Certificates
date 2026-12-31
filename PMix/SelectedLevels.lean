module

public import PMix.Sieve

/-! # Arbitrary unions of levels and their Fourier rows -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}


def selected (E : Set ℝ) (q : ℕ) := univ.sigma (fun J ↦ P.sieve E q J)
def slotSet (q : ℕ) (b : Σ _ : Fin (n+2), ℕ) := (P.level q).floorSet b.1 b.2

theorem sel_lt {b : Σ _ : Fin (n+2), ℕ} (hb : b ∈ P.selected E q) :
    b.2 < P.clock q b.1 := P.in_sieve (mem_sigma.mp hb).2

theorem sel_cover (hs : E ⊆ Set.Ico 0 1) (he : (P.level q).Names (flag E)) :
    E = ⋃ b ∈ P.selected E q, P.slotSet q b := by
  apply Set.Subset.antisymm
  · intro t ht
    have ht' : t ∈ base x := by rw [base,P.norm.2]; exact hs ht
    obtain ⟨J,v,hv,hy⟩ := (P.level q).path.reach (even_valid _) (P.level q).cut ht'
    exact Set.mem_iUnion₂.mpr ⟨⟨J,v⟩,mem_sigma.mpr ⟨mem_univ _,(P.name_mem he hv hy).mpr ht⟩,hy⟩
  exact Set.iUnion₂_subset fun b hb ↦ (mem_filter.mp (mem_sigma.mp hb).2).2

theorem sel_disjoint (E : Set ℝ) (q : ℕ) :
    ∀ b ∈ P.selected E q, ∀ c ∈ P.selected E q, b ≠ c →
      Disjoint (P.slotSet q b) (P.slotSet q c) := by
  rintro ⟨J,u⟩ hu ⟨L,v⟩ hv hn
  refine (P.level q).path.level_disjoint (even_valid _) (P.level q).cut
    (P.sel_lt hu) (P.sel_lt hv) ?_
  intro he
  change (J,u) = (L,v) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact hn rfl

theorem recover_selected (hs : E ⊆ Set.Ico 0 1) (he : (P.level q).Names (flag E)) :
    event E =
      ∑ J, ∑ v ∈ P.sieve E q J, rep (evenOrder n) P.norm (up (v+0))
        (event ((P.level q).floorSet J 0)) := by
  conv_lhs => rw [P.sel_cover hs he]
  rw [event_sum _ (P.slotSet q) (fun b hb ↦ (P.level q).floor_meas (P.sel_lt hb))
    (P.sel_disjoint E q)]
  unfold selected
  rw [sum_sigma]
  refine sum_congr rfl fun J _ ↦ sum_congr rfl fun v hv ↦ ?_
  exact ((P.level q).move P.norm (P.in_sieve hv)).symm

end PMix.Reversal.Chain
