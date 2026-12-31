module

public import PCoeff.LineageNames
public import PMix.Follow
public import PMix.StableFloor
public import PMix.Depth

/-! # Following the first subcolumn uniformly in scale -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Cuts
open MeasureTheory Filter
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



theorem advance {b : ℕ} {t : ℝ} (ht : t ∈ (P.level p).floorSet I a) :
    (exchange R₀.π (R₀.strip x))^[b] t ∈ (P.level p).floorSet I (b+a) := by
  rw [← R₀.label]
  obtain ⟨t,ht,rfl⟩ := ht
  exact ⟨t,ht,Function.iterate_add_apply _ _ _ _⟩

theorem after_return {b r : ℕ} {t : ℝ} (ht : t ∈ (P.level p).floorSet I a)
    (he : b+a = r + P.clock p I) :
    ∃ J, (exchange R₀.π (R₀.strip x))^[b] t ∈ (P.level p).floorSet J r := by
  rw [← R₀.label]
  obtain ⟨t,ht,rfl⟩ := ht
  have hc := (P.level p).path.tower R₀.valid (P.level p).cut ht
  have hq := (P.level p).path.valid R₀.valid
  obtain ⟨J,hJ⟩ := hq.top_cover hc.1.2.2.2.1
  refine ⟨J,_,hJ,?_⟩
  rw [← Function.iterate_add_apply,he,Function.iterate_add_apply]
  exact congrArg _ hc.1.2.2.1.symm

theorem follows {s d b : ℕ} (hc : P.parts.Common d R₀.first) (hs : p ≤ s)
    (hb : b ≤ P.clock s R₀.first) (hu : u < P.clock (s+d) J) {y z : ℝ}
    (hy : y ∈ (P.level (s+d)).floorSet J u) (hz : z ∈ (P.level (s+d)).floorSet J u) :
    ∃ I a, a < P.clock p I ∧
      (exchange R₀.π (R₀.strip x))^[b] y ∈ (P.level p).floorSet I a ∧
      (exchange R₀.π (R₀.strip x))^[b] z ∈ (P.level p).floorSet I a := by
  by_cases hh : b+u < P.clock (s+d) J
  · exact P.same (hs.trans (Nat.le_add_right _ d)) hh (P.advance hy) (P.advance hz)
  let r := b+u-P.clock (s+d) J
  have hr : r < P.clock s R₀.first := by unfold r; omega
  have step (t : ℝ) (ht : t ∈ (P.level (s+d)).floorSet J u) :
      (exchange R₀.π (R₀.strip x))^[b] t ∈ (P.level s).floorSet R₀.first r := by
    obtain ⟨L,hL⟩ := P.after_return (b:=b) (r:=r) ht (by unfold r; omega)
    have he := P.parts.occ_embeds (Nat.le_add_right _ d) (hc s L)
    have ht' := he.2 r hr
    rw [zero_add] at ht'
    exact ht' hL
  exact P.same hs hr (step _ hy) (step _ hz)

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Cuts
open MeasureTheory Filter
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



def fraction (D : Settings A) (δ σ : ℝ) (k : ℕ) := δ*σ / D.B^k * σ

theorem width_lower (p k : ℕ) (J : Fin (n+2)) :
    fraction D δ σ k * P.mesh p ≤ (P.level (p+k)).width J := by
  have hp := P.regular.at_height p
  have hq := P.regular.at_height (p+k)
  have hb := D.two
  have hd := P.regular.rich.pos
  have hs := P.positive
  have hu := (Stretch.words P.regular.rich.adm D.stretch
    (Window.segment ω p k)).grows _ hp.nonneg
  rw [seg_len,← height_add] at hu
  unfold fraction mesh
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((P.level p).inside 0) (by positivity)).trans
    ((P.level p).inside_size (P.level (p+k)) P.norm hp hq hd hs (by positivity) hu 0 J)

theorem stable {d e : ℕ} (hc : P.parts.Common d R₀.first) (hq : q ≤ P.clock (p+e) R₀.first)
    {f : ℝ → ℝ} (hf : (P.level p).Names f) :
    Stable (exchange R₀.π (R₀.strip x)) f (base (P.level p).width) q
      (fraction D δ σ (e+d) * P.mesh p) := by
  intro y hy
  let U := P.level (p+e+d)
  have hy' : y ∈ base x := by rwa [base,P.norm.2]
  obtain ⟨J,u,hu,ht⟩ := U.path.reach R₀.valid U.cut hy'
  refine ⟨U.floorSet J u,U.floor_meas hu,?_,?_⟩
  · rw [U.mass P.norm hu]
    have he := P.width_lower p (e+d) J
    rw [← Nat.add_assoc] at he
    exact he
  intro l hl z hz
  obtain ⟨I,v,hv,hy,hz⟩ := P.follows hc (Nat.le_add_right p e) (hl.trans hq) hu ht hz
  refine ⟨hf _ _ hv _ hz _ hy,?_⟩
  intro hm
  have he := (P.level p).bottom_only hv hy hm
  subst v
  exact (P.level p).bottom_in I hz

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Cuts
open MeasureTheory Filter
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}




theorem clock_below (p : ℕ) (J : Fin (n+2)) :
    δ * total (height A h ω p) ≤ P.clock p J := by
  rw [P.clock_eq]
  exact (P.regular.at_height p).spread J

theorem depth (C : ℝ) :
    ∃ e : ℕ, ∀ p q : ℕ, (q:ℝ) ≤ C * total (height A h ω p) → q ≤ P.clock (p+e) R₀.first := by
  have hd := P.regular.rich.pos
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (C/δ) (by norm_num : (1:ℝ) < 2)
  refine ⟨e,?_⟩
  intro p q hq
  have hp := P.regular.at_height p
  have hv := geometric_growth P.regular.rich hp (Window.segment ω p e)
  rw [seg_len,← height_add] at hv
  rw [← Nat.cast_le (α:=ℝ)]
  apply hq.trans
  apply le_trans _ (P.clock_below (p+e) R₀.first)
  apply le_trans _ (mul_le_mul_of_nonneg_left hv hd.le)
  rw [← mul_assoc,mul_comm δ]
  exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ hd).mp he).le hp.pos.le

theorem short_blocks (C : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ p q : ℕ, (q:ℝ) ≤ C * total (height A h ω p) →
      ∃ b, Gap (exchange R₀.π (R₀.strip x)) (base (P.level p).width) b ∧ q ≤ N*b := by
  have hd := P.regular.rich.pos
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (C/δ))
  obtain ⟨hN,hN'⟩ := max_lt_iff.mp hN
  refine ⟨N,Nat.cast_pos.mp hN,?_⟩
  intro p q hq
  obtain ⟨J,_,hJ⟩ := exists_min_image univ (P.clock p) univ_nonempty
  refine ⟨P.clock p J,(P.level p).gap (fun i ↦ hJ i (mem_univ i)),?_⟩
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_mul]
  refine hq.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (P.clock_below p J) hN.le))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ hd).mp hN').le (P.regular.at_height p).pos.le

theorem all_fit (hq : 2 * total (height A h ω p) ≤ (q:ℝ)) (I J : Fin (n+2)) :
    P.clock p I + P.clock p J ≤ q := by
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_add]
  exact (add_le_add (P.clock_high _ I) (P.clock_high _ J)).trans (by rwa [← two_mul])

end PMix.Lineage.Chain
end
