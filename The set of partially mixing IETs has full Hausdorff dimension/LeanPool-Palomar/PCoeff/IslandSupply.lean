module

public import PCoeff.ClockLower

/-! # A direct model criterion for insertion into exact levels -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Radial.Plant Radial.Site Radial.Charts
variable {ι : Type} [Fintype ι] {p₀ ε : ℝ} (F : Free (gauge C M) p₀ ι)
  (S : ℕ → Option (Bundle (Gaps r A J))) {E : List ι → ℕ → List ι → Prop}

variable {u : ℝ} (H : Detector r A J)


variable (O : PMix.Fixed.Clock.Origin r) {g : Bool}

def ready_models (u p : ℝ) (s : Set (Space k)) :=
  ∃ q : ℕ, 0 < q ∧ ∀ᶠ n in atTop, ∃ U : Finset (Block r A J (n*q)),
    ↑U ⊆ (window C hs H u).safe (n*q) ∧
    ∀ {ι : Type} [Fintype ι] (F : Free (gauge C M) p ι), offers C M F U →
      (∀ i, F.item i ∈ Plant.safe (window C hs H u)) → a ≤ p → ∀ ε : ℝ, 0 < ε → Nonempty (Model (charts C M hs hc) p ε s)


theorem insert_from_models (B : Boundary C M (window C hs H)) (hg : O.CleanOrder g)
    {l₀ : ℝ} (hl₀ : l₀ < k)
    (h : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ p ∈ Ico a (k:ℝ), l₀ < p → ready_models C M hs hc H u p (O.levels u)) :
    (sectionOf C M _ B).Insert Set.univ g := by
  have : NeZero k := C.ne
  have hk : 1 ≤ k := le_trans (by decide : 1 ≤ 2) C.rank
  let E := charts C M hs hc
  obtain ⟨K,hK⟩ := depth_exists E
  obtain ⟨l,hl,hL⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (tilt_eventual (gauge C M) K)
  refine ⟨max l₀ l,max_lt hl₀ hl,?_⟩
  filter_upwards [h] with u hu p hp hpl he
  obtain ⟨h₀,hpl⟩ := max_lt_iff.mp hpl
  obtain ⟨q,hq,h⟩ := hu p hp h₀
  obtain ⟨n,⟨U,hU,ha⟩,hn⟩ := (h.and (Plant.choose he q hq)).exists
  obtain ⟨ι,hι,F,hf,hs',hm⟩ := hn U hU
  have ht := ha F ⟨hf,hm⟩ hs'
  have hi : ∀ᶠ ε in 𝓝[>] (0:ℝ), Nonempty (Model E p ε (O.levels u)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ht hp.1 ε hε
  have hz := models_dimension hk hK (hL ⟨hpl,hp.2⟩) hi
  have hd := hz.trans ((O.dim_levels hg u).trans (order_le (Set.mem_univ O.π)))
  have hn : inClass (Set.univ : Orders k) g (both u) ≠ ∞ :=
    ne_of_lt (class_le.trans_lt (lt_top_iff_ne_top.mpr (D_ne_top hk)))
  have h' := ENNReal.toReal_mono hn hd
  rw [ENNReal.toReal_ofReal'] at h'
  exact (le_max_left _ _).trans h'

end Return

end PMix.Fixed
