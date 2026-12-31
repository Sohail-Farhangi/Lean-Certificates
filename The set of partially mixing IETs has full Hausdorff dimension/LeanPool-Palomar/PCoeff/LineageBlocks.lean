module

public import PCoeff.LineageChannels
public import PCoeff.LineageFollow
public import PMix.BlockEvent
public import PMix.BlockFactors
public import PMix.BlockExpansion
public import PMix.BlockLaw
public import PMix.Shifted
public import PMix.BlockPair

/-! # Uniform estimates on consecutive floor blocks -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



def blockSet (p : ℕ) (I : Fin (n+2)) (l : ℕ) : Set ℝ :=
    ⋃ a ∈ range l, (P.level p).floorSet I a

variable {l : ℕ}

theorem block_meas (hl : l ≤ P.clock p I) : MeasurableSet (P.blockSet p I l) :=
  Finset.measurableSet_biUnion _ fun _ ha ↦ (P.level p).floor_meas ((mem_range.mp ha).trans_le hl)

theorem block_disjoint (hl : l ≤ P.clock p I) :
    ∀ a ∈ range l, ∀ b ∈ range l, a ≠ b →
      Disjoint ((P.level p).floorSet I a) ((P.level p).floorSet I b) := by
  intro a ha b hb hn
  exact (P.level p).path.level_disjoint R₀.valid (P.level p).cut
    ((mem_range.mp ha).trans_le hl) ((mem_range.mp hb).trans_le hl)
    (fun he ↦ hn (Prod.mk.inj he).2)

theorem block_mass (hl : l ≤ P.clock p I) :
    μ.real (P.blockSet p I l) = l * (P.level p).width I := by
  unfold blockSet
  rw [measureReal_biUnion_finset (fun i hi j hj ↦ P.block_disjoint hl i hi j hj)
    (fun _ ha ↦ (P.level p).floor_meas ((mem_range.mp ha).trans_le hl))]
  exact (sum_congr rfl fun _ ha ↦ (P.level p).mass P.norm
    ((mem_range.mp ha).trans_le hl)).trans (by simp)

theorem block_event (hl : l ≤ P.clock p I) :
    event (P.blockSet p I l) = ∑ a ∈ range l, event ((P.level p).floorSet I a) :=
  event_sum _ _ (fun _ ha ↦ (P.level p).floor_meas ((mem_range.mp ha).trans_le hl))
    (P.block_disjoint hl)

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



variable {l : ℕ}


theorem wide_factors {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∃ τ b : ℝ, ∀ p l : ℕ, ∀ t : ℝ, Tower.Factors (P.parts.wide p l t)
      (Cascade.fault (height A h ω) ε t) p K t τ b := by
  obtain ⟨d,hc⟩ := P.common
  have hb := D.two
  have hd := P.regular.rich.pos
  refine ⟨d+2,ε / D.B ^ d,δ / D.B ^ (d+2),?_⟩
  intro p l t
  apply P.parts.factors_wide
  refine ⟨by omega,by positivity,by positivity,?_⟩
  intro s hs q hq J
  exact ⟨_,P.parts.row_factor hs hq t J,fun h hf ↦ P.strict hc he hq h hf J⟩

theorem block_cap (hl : ∀ I, l ≤ P.clock p I) (q : ℕ) (hq : p ≤ q) :
    Sampling.Capped (fun t ↦ P.parts.wide p l t q) (total (height A h ω q)) δ⁻¹ := by
  have hu := P.regular.at_height q
  refine P.parts.wide_cap hq hl hu.pos P.regular.rich.pos ?_ (P.clock_high q)
  intro J
  change _ ≤ (P.clock q J:ℝ)
  rw [P.clock_eq]
  exact hu.spread J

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



variable {l : ℕ}


theorem recover_block (hp : p ≤ q) (hl : l ≤ P.clock p I) :
    event (P.blockSet p I l) =
      ∑ J, ∑ v ∈ P.parts.block p q l J I, rep R₀.π (R₀.norm P.norm) (up (v+0))
        (event ((P.level q).floorSet J 0)) := by
  rw [P.block_event hl]
  refine (sum_congr rfl fun a ha ↦ P.recover hp ((mem_range.mp ha).trans_le hl)).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun J _ ↦ ?_
  rw [P.parts.block_sum hp hl,sum_comm]
  simp only [Nat.add_zero]

theorem wide_entry (hp : p ≤ q) (hl : l ≤ P.clock p I) (t : ℝ) (J : Fin (n+2)) :
    ∑ v ∈ P.parts.block p q l J I, Tower.phase (t*v) =
      (P.clock q J:ℂ) * P.parts.wide p l t q J I / ((1:ℕ):ℂ) := by
  rw [Nat.cast_one,div_one]
  exact P.parts.wide_entry hp hl t J

def expansion_block (hp : p ≤ q) (hl : l ≤ P.clock p I) (t : ℝ) :
    Tower.FloorExpansion (fun j ↦ rep R₀.π (R₀.norm P.norm) (up j)) t
      (event (P.blockSet p I l)) (P.parts.wide p l t q) where
  initial := I
  initialHeight := 1
  height_pos := Nat.one_pos
  offset := 0
  height := P.clock q
  bottom := fun J ↦ event ((P.level q).floorSet J 0)
  occ := fun J ↦ P.parts.block p q l J I
  pulse := (P.level q).pulse P.norm
  area := (P.level q).pulse_area P.norm
  row := fun J ↦ P.wide_entry hp hl t J
  recover := P.recover_block hp hl

theorem expands_block (hl : l ≤ P.clock p I) :
    Expands (height A h ω) (P.parts.wide p l) p (fun j ↦ rep R₀.π (R₀.norm P.norm) (up j))
      (event (P.blockSet p I l)) := by
  intro q hq t
  exact ⟨P.expansion_block hq hl t,P.clock_high q,fun x J ↦ P.wide_entry hq hl x J⟩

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



variable {l : ℕ}


def blockLaw (p : ℕ) (I : Fin (n+2)) (l : ℕ) :=
    law (rep R₀.π (R₀.norm P.norm)) (event (P.blockSet p I l))

instance block_finite (p : ℕ) (I : Fin (n+2)) (l : ℕ) :
    IsFiniteMeasure (P.blockLaw p I l) := by unfold blockLaw; infer_instance

theorem block_grid :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ p l : ℕ, (∀ I, l ≤ P.clock p I) → ∀ I,
      Cascade.GridEstimate (P.blockLaw p I l)
        (height A h ω) p (D.η/2/2) (1/(2*D.B)) c C := by
  have hη := D.rad
  have hb := D.two
  have hd := P.regular.rich.pos
  obtain ⟨K,τ,b,hf⟩ := P.wide_factors (show 0 < D.η/2/2 by positivity)
  have h₁ := (hf 0 0 0).K_pos
  have h₂ := (hf 0 0 0).τ_pos
  have h₃ := (hf 0 0 0).weight
  refine ⟨lossRate K b τ,pulseCost (Fin (n+2)) b τ *
      gridCost (Fin (n+2)) δ⁻¹ (17+(1/(2*D.B))⁻¹),by unfold lossRate; positivity,
      by unfold gridCost pulseCost; positivity,?_⟩
  intro p l hl I
  have hp := pulse_law (ν:=P.blockLaw p I l) (turn_meas _) (turn_time _)
    le_rfl (fun j _ ↦ (P.regular.at_height j).pos) (P.expands_block (hl I)) (hf p l)
  exact hp.grid (β:=1/(2*D.B)) (by positivity) (by
    rw [div_le_iff₀ (by positivity)]
    linarith) (by unfold pulseCost; positivity)
    (by positivity) (fun s _ ↦ P.total_one s) (law_ae _ _) (P.block_cap hl)

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter
open scoped Classical InnerProductSpace
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


def shifted (p : ℕ) (I : Fin (n+2)) (l j : ℕ) : Set ℝ :=
    ⋃ a ∈ range l, (P.level p).floorSet I (j+a)

theorem shift_meas (hj : u + l ≤ P.clock p I) : MeasurableSet (P.shifted p I l u) := by
  refine Finset.measurableSet_biUnion _ fun a ha ↦ (P.level p).floor_meas ?_
  exact (Nat.add_lt_add_left (mem_range.mp ha) u).trans_le hj

theorem shift_eq (hj : u + l ≤ P.clock p I) :
    rep R₀.π (R₀.norm P.norm) (up u) (event (P.blockSet p I l)) =
      event (P.shifted p I l u) := by
  have hb : P.blockSet p I l ⊆ Set.Ico 0 1 := by
    apply Set.iUnion₂_subset
    intro a _
    have he := (P.level p).path.level_base R₀.valid (P.level p).cut I a
    rwa [base,P.norm.2] at he
  apply transport _ _ _ (P.block_meas (by omega)) (P.shift_meas hj) hb
  simp only [blockSet,shifted,Stage.floorSet,Rauzy.level,Set.image_iUnion,← R₀.label,
    Function.iterate_add,Set.image_comp]


theorem shift_disj (hj : u + l ≤ P.clock p I) (h : 2*l ≤ u) :
    Disjoint (P.shifted p I l u) (P.blockSet p I (2*l)) := by
  apply Set.disjoint_left.mpr
  intro y hy hz
  obtain ⟨a,ha,ha'⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨b,hb,hb'⟩ := Set.mem_iUnion₂.mp hz
  have h₁ := mem_range.mp ha
  have h₂ := mem_range.mp hb
  exact Set.disjoint_left.mp ((P.level p).path.level_disjoint R₀.valid (P.level p).cut
    (i:=I) (j:=I) (show u+a < P.clock p I by omega) (show b < P.clock p I by omega)
    (fun he ↦ (show u+a ≠ b by omega) (Prod.mk.inj he).2)) ha' hb'

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter
open scoped Classical InnerProductSpace
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


theorem shift_pair (hl : 4*l ≤ P.clock p I) (hu : u < l) :
    let U := rep R₀.π (R₀.norm P.norm)
    let f := event (P.blockSet p I l)
    let g := event (P.blockSet p I (2*l))
    ⟪U (up u) f - U (up (u+2*l)) f,g⟫_ℂ = (‖f‖^2:ℝ) := by
  dsimp only
  have h₁ : u+l ≤ P.clock p I := by omega
  have h₂ : u+2*l+l ≤ P.clock p I := by omega
  have h₃ : 2*l ≤ P.clock p I := by omega
  have hs : P.shifted p I l u ⊆ P.blockSet p I (2*l) := by
    refine Set.iUnion₂_subset fun a ha y hy ↦ ?_
    have := mem_range.mp ha
    exact Set.mem_iUnion₂.mpr ⟨u+a,mem_range.mpr (by omega),hy⟩
  have hm := event_energy (P.shift_meas h₁)
  rw [← P.shift_eq h₁,LinearIsometryEquiv.norm_map] at hm
  rw [inner_sub_left,P.shift_eq h₁,P.shift_eq h₂,
    event_pair (P.shift_meas h₁) (P.block_meas h₃),
    event_pair (P.shift_meas h₂) (P.block_meas h₃),
    Set.inter_eq_left.mpr hs,Set.disjoint_iff_inter_eq_empty.mp (P.shift_disj h₂ (by omega)),
    measureReal_empty,Complex.ofReal_zero,sub_zero,hm]


theorem filter_pair (hl : 4*l ≤ P.clock p I) :
    let U := rep R₀.π (R₀.norm P.norm)
    let f := event (P.blockSet p I l)
    let g := event (P.blockSet p I (2*l))
    ‖⟪filtered U l f,g⟫_ℂ‖ = l * ‖f‖^2 := by
  dsimp only
  rw [filtered,sum_inner]
  rw [sum_congr rfl (fun _ ha ↦ P.shift_pair hl (mem_range.mp ha))]
  simp [nsmul_eq_mul]

theorem block_twice (hl : 4*l ≤ P.clock p I) :
    ‖event (P.blockSet p I (2*l))‖^2 = 2*‖event (P.blockSet p I l)‖^2 := by
  have h₁ : l ≤ P.clock p I := by omega
  have h₂ : 2*l ≤ P.clock p I := by omega
  rw [event_energy (P.block_meas h₂),event_energy (P.block_meas h₁),
    P.block_mass h₁,P.block_mass h₂,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

end PMix.Lineage.Chain
end
