module

public import PCoeff.LineageFactors
public import PMix.FloorMotion
public import PMix.RecoverFloor
public import PMix.FloorExpansion
public import PMix.FloorLaw

/-! # Spectral projections of the actual floors -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Rauzy PMix.Motion PMix.Tower MeasureTheory Set
open scoped InnerProductSpace
namespace PMix.Lineage.Stage

variable {n : ℕ} {R₀ : Docket n} {x h : Row (n+2)} {σ : ℝ} (W : Stage R₀ x h σ) {J : Fin (n+2)} {u : ℕ}

theorem move (hx : Normalized x) (hu : u < (itinerary W.word J).length) :
    rep R₀.π (R₀.norm hx) (up u) (event (W.floorSet J 0)) = event (W.floorSet J u) := by
  apply transport R₀.π (R₀.norm hx) u (W.floor_meas (itinerary_pos _ _)) (W.floor_meas hu)
  · have he := W.path.level_base R₀.valid W.cut J 0
    rwa [base,hx.2] at he
  rw [← R₀.label]
  simp [floorSet,level]

theorem pulse (hx : Normalized x) (J : Fin (n+2)) :
    OrthogonalPulse (fun j ↦ rep R₀.π (R₀.norm hx) (up j))
      (event (W.floorSet J 0)) (itinerary W.word J).length := by
  intro i hi j hj hn
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hd := W.path.level_disjoint R₀.valid W.cut hi' hj'
    (fun he ↦ hn (Prod.mk.inj he).2.symm)
  change Disjoint (W.floorSet J i) (W.floorSet J j) at hd
  rw [W.move hx hi',W.move hx hj',event_pair (W.floor_meas hi') (W.floor_meas hj'),
    disjoint_iff_inter_eq_empty.mp hd,measureReal_empty,Complex.ofReal_zero]

theorem pulse_area (hx : Normalized x) (J : Fin (n+2)) :
    ((itinerary W.word J).length : ℝ) * ‖event (W.floorSet J 0)‖^2 ≤ 1 := by
  have hh := itinerary_pos W.word J
  rw [event_energy (W.floor_meas hh),W.mass hx hh, W.length,← W.area hx]
  refine Finset.single_le_sum (f:=fun i ↦ h i * W.width i) (fun i _ ↦ ?_) (Finset.mem_univ J)
  rw [← W.length]
  exact mul_nonneg (Nat.cast_nonneg _) (W.positive i).le

end PMix.Lineage.Stage
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}

def copies (p q : ℕ) (I : Fin (n+2)) :=
    univ.sigma (fun J ↦ P.parts.occ p q J I)

def pieceAt (q a : ℕ) (b : Σ _ : Fin (n+2), ℕ) :=
    (P.level q).floorSet b.1 (b.2 + a)

theorem copy_lt (hp : p ≤ q) (ha : a < P.clock p I) {b : Σ _ : Fin (n+2), ℕ}
    (hb : b ∈ P.copies p q I) : b.2 + a < P.clock q b.1 :=
  (Nat.add_lt_add_left ha _).trans_le (P.parts.occ_embeds hp (mem_sigma.mp hb).2).1

theorem piece_cover (hp : p ≤ q) (ha : a < P.clock p I) :
    (P.level p).floorSet I a = ⋃ b ∈ P.copies p q I, P.pieceAt q a b := by
  apply Set.Subset.antisymm
  · intro t ht
    have ht' := (P.level p).path.level_base R₀.valid (P.level p).cut I a ht
    obtain ⟨J,v,hv,hx⟩ := (P.level q).path.reach R₀.valid (P.level q).cut ht'
    obtain ⟨u,rfl,he⟩ := P.parts.recognize (I:=I) (J:=J) hp ha hv hx ht
    exact Set.mem_iUnion₂.mpr ⟨⟨J,u⟩,mem_sigma.mpr ⟨mem_univ _,P.parts.embeds_occ he⟩,hx⟩
  exact Set.iUnion₂_subset fun b hb ↦ (P.parts.occ_embeds hp (mem_sigma.mp hb).2).2 a ha

theorem piece_disjoint (hp : p ≤ q) (ha : a < P.clock p I) :
    ∀ b ∈ P.copies p q I, ∀ c ∈ P.copies p q I, b ≠ c →
      Disjoint (P.pieceAt q a b) (P.pieceAt q a c) := by
  rintro ⟨J,u⟩ hu ⟨L,v⟩ hv hn
  refine (P.level q).path.level_disjoint R₀.valid (P.level q).cut
    (P.copy_lt hp ha hu) (P.copy_lt hp ha hv) ?_
  intro he
  change (J,u+a) = (L,v+a) at he
  obtain ⟨rfl,hh⟩ := Prod.mk.inj he
  obtain rfl := Nat.add_right_cancel hh
  exact hn rfl

theorem recover (hp : p ≤ q) (ha : a < P.clock p I) :
    event ((P.level p).floorSet I a) =
      ∑ J, ∑ u ∈ P.parts.occ p q J I, rep R₀.π (R₀.norm P.norm) (up (u+a))
        (event ((P.level q).floorSet J 0)) := by
  rw [P.piece_cover hp ha,event_sum _ (P.pieceAt q a)
    (fun b hb ↦ (P.level q).floor_meas (P.copy_lt hp ha hb)) (P.piece_disjoint hp ha)]
  unfold copies
  rw [sum_sigma]
  refine sum_congr rfl fun J _ ↦ sum_congr rfl fun u hu ↦ ?_
  exact ((P.level q).move P.norm (P.copy_lt hp ha
    (b:=⟨J,u⟩) (mem_sigma.mpr ⟨mem_univ _,hu⟩))).symm

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}


def expansion (hp : p ≤ q) (ha : a < P.clock p I) (t : ℝ) :
    Tower.FloorExpansion (fun j ↦ rep R₀.π (R₀.norm P.norm) (up j)) t
      (event ((P.level p).floorSet I a)) (P.parts.rows p t q) where
  initial := I
  initialHeight := P.clock p I
  height_pos := P.parts.pos _ _
  offset := a
  height := P.clock q
  bottom := fun J ↦ event ((P.level q).floorSet J 0)
  occ := fun J ↦ P.parts.occ p q J I
  pulse := (P.level q).pulse P.norm
  area := (P.level q).pulse_area P.norm
  row := fun J ↦ P.parts.rows_eq p q t J I
  recover := P.recover hp ha

theorem expands (ha : a < P.clock p I) :
    Expands (height A h ω) (P.parts.rows p) p (fun j ↦ rep R₀.π (R₀.norm P.norm) (up j))
      (event ((P.level p).floorSet I a)) := by
  intro q hq t
  exact ⟨P.expansion hq ha t,P.clock_high q,fun x J ↦ P.parts.rows_eq p q x J I⟩

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



def floorLaw (p : ℕ) (I : Fin (n+2)) (a : ℕ) :=
    law (rep R₀.π (R₀.norm P.norm)) (event ((P.level p).floorSet I a))

instance finite_law (p : ℕ) (I : Fin (n+2)) (a : ℕ) :
    IsFiniteMeasure (P.floorLaw p I a) := by unfold floorLaw; infer_instance

theorem floor_support (p : ℕ) (I : Fin (n+2)) (a : ℕ) :
    ∀ᵐ t ∂P.floorLaw p I a, t ∈ Set.Ico (0:ℝ) 1 := law_ae _ _

theorem floor_grid (ha : a < P.clock p I) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ Cascade.GridEstimate (P.floorLaw p I a)
      (height A h ω) p (D.η/2/2) (1/(2*D.B)) c C := by
  have hη := D.rad
  have hb := D.two
  obtain ⟨K,τ,b,hf⟩ := P.factors (show 0 < D.η/2/2 by positivity) p
  obtain ⟨R,hr,hm⟩ := P.row_cap p
  have h₁ := (hf 0).K_pos
  have h₂ := (hf 0).τ_pos
  have h₃ := (hf 0).weight
  have hp := pulse_law (ν:=P.floorLaw p I a) (turn_meas _) (turn_time _)
    le_rfl (fun j _ ↦ (P.regular.at_height j).pos) (P.expands ha) hf
  have hl := hp.grid (β:=1/(2*D.B)) (by positivity) (by
    rw [div_le_iff₀ (by positivity)]
    linarith) (by unfold pulseCost; positivity)
    hr (fun s _ ↦ P.total_one s) (P.floor_support p I a) hm
  exact ⟨_,_,by unfold lossRate; positivity,by unfold gridCost pulseCost; positivity,hl⟩

end PMix.Lineage.Chain
end
