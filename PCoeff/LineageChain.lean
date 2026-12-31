module

public import PCoeff.LineageTower
public import PCoeff.LineageDiffuse
public import PMix.Chain
public import PMix.ChainParts
public import PMix.Common

/-! # Nested induction chains and the common first subcolumn -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Tree Matrix Filter Topology
open scoped Matrix
namespace PMix.Lineage

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

structure Chain (R₀ : Docket n) (x : Row (n+2)) (D : Settings A) (δ σ : ℝ) (h : Row (n+2)) (ω : ℕ → ι)
    where
  norm : Normalized x
  positive : 0 < σ
  regular : Fit D δ h ω
  level : ∀ b : ℕ, Stage R₀ x (height A h ω b) σ
  refine_next : ∀ b, (level b).Refines (level (b+1))

namespace Chain

variable (P : Chain R₀ x D δ σ h ω)

def mesh (b : ℕ) := total (P.level b).width

def clock (b : ℕ) (i : Fin (n+2)) := (itinerary (P.level b).word i).length

theorem clock_eq (b : ℕ) (i : Fin (n+2)) :
    (P.clock b i:ℝ) = height A h ω b i := (P.level b).length _

theorem mesh_zero : Tendsto P.mesh atTop (𝓝 0) := by
  have hd := P.regular.rich.pos
  refine squeeze_zero (fun b ↦ (P.level b).positive 0 |>.le.trans ((P.level b).le_total 0))
    (fun b ↦ ?_) ((scales_top P.regular).const_mul_atTop hd).inv_tendsto_atTop
  have he := P.regular.at_height b
  change P.mesh b ≤ (δ * total (height A h ω b))⁻¹
  rw [← one_div,le_div_iff₀ (mul_pos hd he.pos),mul_comm]
  exact (P.level b).le_area P.norm he

theorem clock_top (j : ℕ → Fin (n+2)) :
    Tendsto (fun b ↦ P.clock b (j b)) atTop atTop := by
  refine tendsto_atTop.2 fun N ↦ ?_
  have ht := (scales_top P.regular).const_mul_atTop P.regular.rich.pos
  filter_upwards [ht.eventually (eventually_ge_atTop (N:ℝ))] with b hb
  rw [← Nat.cast_le (α := ℝ),P.clock_eq]
  exact hb.trans ((P.regular.at_height b).spread _)

end Chain

end PMix.Lineage
end

section
open PMix.Wedge PMix.Rauzy PMix.Window PMix.Columns Matrix
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)

theorem link {p q : ℕ} (h : p ≤ q) :
    ∃ v, (P.level q).word = (P.level p).word ++ v ∧
      Walk R₀.row v R₀.row := by
  induction q, h using Nat.le_induction with
  | base => exact ⟨[],(List.append_nil _).symm,.nil _⟩
  | succ q _ ih =>
    obtain ⟨v,he,hv⟩ := ih
    obtain ⟨u,he',hu,_⟩ := P.refine_next q
    exact ⟨v ++ u,by rw [he',he,List.append_assoc],hv.append hu⟩

def parts : Partitions (Fin (n+2)) where
  h := P.clock
  pos := fun _ _ ↦ itinerary_pos _ _
  floor := fun p ↦ (P.level p).floorSet
  occupied := by
    intro p I u hu
    have hp := (P.level p).positive I
    rw [← (P.level p).mass P.norm hu] at hp
    by_contra! he
    rw [he] at hp
    simp at hp
  unique := by
    intro p I u J v hu hv b hb hb'
    by_contra he
    have hd := (P.level p).path.level_disjoint R₀.valid (P.level p).cut hu hv
      (show (I,u) ≠ (J,v) from fun h ↦ he (Prod.mk.inj h))
    exact Set.disjoint_left.mp hd hb hb'
  span := by
    intro p q hh J m hm
    obtain ⟨v,he,hv⟩ := P.link hh
    let U := P.level p
    let V := P.level q
    have hw : Widths v U.width V.width := by
      apply hv.width_iff.mpr
      refine ⟨V.positive,?_⟩
      apply Matrix.mulVec_injective_of_isUnit (U.path.product_isUnit ℝ)
      change V.word = U.word ++ v at he
      rw [← (U.path.width_iff.mp U.cut).2,mulVec_mulVec,← product_append,← he]
      exact (V.path.width_iff.mp V.cut).2
    unfold clock at hm ⊢
    rw [he] at hm ⊢
    exact U.path.full_block R₀.valid U.cut hv hw hm

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)

theorem full : P.parts.Full := by
  intro p J I
  obtain ⟨m,hm,he⟩ := (P.level p).has_piece _ (P.refine_next p) I J 0 (itinerary_pos _ _)
  exact ⟨m,mem_filter.mpr ⟨mem_range.mpr hm,he⟩⟩

theorem common : ∃ d, P.parts.Common d R₀.first := by
  have hδ := P.regular.rich.pos
  have hs := P.positive
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (1/(σ*δ)) (by norm_num : (1:ℝ) < 2)
  refine ⟨d,?_⟩
  intro p I
  have hp := P.regular.at_height p
  have hq := P.regular.at_height (p+d)
  have hf := (P.level p).fits (P.level (p+d)) P.norm hp hq hs (by
    have hn := geometric_growth P.regular.rich hp (Window.segment ω p d)
    rw [seg_len,← height_add] at hn
    have hu := mul_le_mul_of_nonneg_right
      ((div_lt_iff₀ (mul_pos hs hδ)).mp hd).le hp.pos.le
    rw [← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hn (mul_pos hs hδ).le)
    linarith only [hu])
  refine mem_filter.mpr ⟨mem_range.mpr (P.parts.pos _ _),?_⟩
  intro t ht
  exact ((P.level p).in_near (P.level (p+d)) hf I (itinerary_pos _ _) ht).1

end PMix.Lineage.Chain
end
