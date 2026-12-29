/-
Portions adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood,
revision 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
Adapted to carry integer labels through the approximation and sampling.
-/
module

public import OAI.Analysis.Littlewood.BlockSampling
public import RankOne.Modulate
public import RankOne.Modes

/-!
# From packed frequencies to columns

The signed interval packing ensures that at most one stationary
contribution matters at a time. Sampling the quadratic phases gives
a uniform maximum estimate in the two circle variables. A separate
mean-square argument supplies the energy needed to round the columns.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open OAI.AsymptoticallyMinimalLittlewood
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Complex QuadraticTail UnitAddTorus Packing Cutoff Sampling

theorem sample_labels {M : ℕ} {p δ : ℝ} {I J : Type} [Fintype I] [Fintype J]
    (a : I → J → ℤ) (c : I → ℂ) (v : J → ℝ) {H : ℕ} (hH : 1≤H)
    (θ : Fin H → J → ℝ)
    (label : I → ℕ) (hlab : ∀ i, label i < M)
    (hfit : ∀ y : J → UnitAddCircle, Fits M p δ (fun l ↦ ∑ i, select label c l i*mFourier (a i) y))
    (hlam : ∀ i, (∑ j, (a i j : ℝ)*v j)≠0)
    (hwidth : ∀ i, |∑ j, (a i j : ℝ)*v j|/(H : ℝ)<1)
    (hpack : ∀ h h' : Fin H, ∀ i i' : I, (h,i)≠(h',i') →
      Disjoint (circleInterval (((∑ j, (a i j : ℝ)*θ h j : ℝ)) : UnitAddCircle)
        (|∑ j, (a i j : ℝ)*v j|/H))
      (circleInterval (((∑ j, (a i' j : ℝ)*θ h' j : ℝ)) : UnitAddCircle)
        (|∑ j, (a i' j : ℝ)*v j|/H)))
    {K : ℝ} (hK : 0≤K) (hδ : 0<δ)
    (hc : ∀ i, ‖c i‖/Real.sqrt |∑ j, (a i j : ℝ)*v j|≤K) :
    ∃ X : (N : ℕ) → Fin N → ℕ → ℂ, ∃ L C : ℝ,
      0≤C ∧ (1-δ)*(∑ i, ‖c i‖^2)≤L ∧
      (∀ N : ℕ, 1≤N → ∀ k, Fits M p δ (X N k)) ∧
      Tendsto (fun N : ℕ ↦ (∑ k : Fin N, energy M (X N k))/(N : ℝ)) atTop (𝓝 L) ∧
      ∀ N : ℕ, 1≤N → ∀ z : ℂ, ‖z‖ = 1 → ∀ t∈Set.Icc (0:ℝ) 1,
        ‖(1/(Real.sqrt N : ℂ))*∑ k : Fin N, (poly M (X N k) z)*realPhase (2*Real.pi*t*k)‖≤K+C/N := by
  classical
  obtain ⟨χ,hχs,hχc,hχi,hχb,hχm⟩ := block_cutoffs hH hδ
  let lam₀ (i : I) := ∑ j, (a i j : ℝ)*v j
  let α (p : Fin H × I) := ∑ j, (a p.2 j : ℝ)*θ p.1 j
  let xstar (h : Fin H) := ((h : ℝ)+1/2)/H
  let lam (p : Fin H × I) := lam₀ p.2
  let b (p : Fin H × I) := α p-lam p*xstar p.1
  let d (p : Fin H × I) := lam p*(xstar p.1)^2/2
  let g (p : Fin H × I) (x : ℝ) : ℂ := (χ p.1 x : ℂ)
  let cp (p : Fin H × I) := c p.2
  let lp (p : Fin H × I) := label p.2
  have hlp (p : Fin H × I) : lp p < M := hlab p.2
  have hgc (p : Fin H × I) : HasCompactSupport (g p) :=
    (hχc p.1).comp_left (show Complex.ofReal 0=0 by simp)
  have hgs (p : Fin H × I) : ContDiff ℝ ∞ (g p) :=
    Complex.ofRealCLM.contDiff.comp (hχs p.1)
  have hgb (p : Fin H × I) (x : ℝ) : ‖g p x‖≤1 := by
    simpa only [g,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hχb p.1 x).1] using (hχb p.1 x).2
  have hgis (p : Fin H × I) : tsupport (g p)⊆Set.Ioo ((p.1 : ℝ)/H) (((p.1 : ℝ)+1)/H) :=
    (tsupport_comp_subset (show Complex.ofReal 0=0 by simp) (χ p.1)).trans (hχi p.1)
  have hgi (p : Fin H × I) : tsupport (g p)⊆Set.Ioo (0:ℝ) 1 := by
    apply (tsupport_comp_subset (show Complex.ofReal 0=0 by simp) (χ p.1)).trans
    exact block_support_unit hH p.1 (hχi p.1)
  have hsparse := stationary_unique hH Prod.fst g α lam (fun p ↦ hlam p.2)
    (fun p ↦ hwidth p.2) hgis (fun p q hpq ↦ hpack p.1 q.1 p.2 q.2 hpq)
  obtain ⟨C,hC,hmax⟩ := mode_uniform g cp lam b d hgc hgs hgi hgb
    (fun p ↦ hlam p.2) hK (fun p ↦ hc p.2) (by
      simpa only [b,xstar,mul_div_assoc] using hsparse)
  have hfreq (p q : Fin H × I) (hpq : p≠q) :
      (lam p≠lam q ∨ ∀ l : ℤ, (l : ℝ)≠b p-b q) ∨ ∀ x, g p x*conj (g q x)=0 := by
    by_cases hh : p.1=q.1
    · left
      by_cases hl : lam p=lam q
      · right
        have hd := disjoint_centers_noninteger
          (div_nonneg (abs_nonneg (lam p)) (Nat.cast_nonneg H))
          (div_nonneg (abs_nonneg (lam q)) (Nat.cast_nonneg H))
          (hpack p.1 q.1 p.2 q.2 hpq)
        have he : b p-b q=α p-α q := by dsimp [b]; rw [hh,hl]; ring
        simpa only [he] using hd
      · exact Or.inl hl
    · right
      intro x
      have hh' := blocks_disjoint hH χ hχi hh x
      simp only [g,Complex.conj_ofReal,← Complex.ofReal_mul,hh',Complex.ofReal_zero]
  have henergy := labels_energy lp hlp g cp lam b d hgc hgs hgi hgb hfreq
  let L := (∑ h : Fin H, ∫ x : ℝ, (χ h x)^2)*(∑ i, ‖c i‖^2)
  have hL : (∑ p : Fin H × I, ‖cp p‖^2*(∫ x : ℝ, ‖g p x‖^2))=L := by
    simp only [cp,g,Complex.norm_real,Real.norm_eq_abs,sq_abs,Fintype.sum_prod_type]
    simp only [L,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hL] at henergy
  let X (N : ℕ) (k : Fin N) (l : ℕ) := modeSum g (select lp cp l) lam b d N k
  have hmode (N : ℕ) (hN : 1≤N) (k : Fin N) (l : ℕ) :
      X N k l=
      ∑ h, (χ h ((k : ℝ)/N) : ℂ)*(∑ i, select label c l i*mFourier (a i)
        (fun j ↦ (((k : ℝ)*θ h j+(N : ℝ)/2*v j*((k : ℝ)/N-xstar h)^2 : ℝ) : UnitAddCircle))) := by
    simp only [X,modeSum,Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro i _
    rw [mFourier_chirp (a i) (θ h) v (show 0<N by omega)]
    dsimp [g,cp,select,lp,lam,lam₀,b,d,α]
    ring
  refine ⟨X,L,C,hC,mul_le_mul_of_nonneg_right hχm.le
    (Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)),?_,henergy,?_⟩
  · intro N hN k
    rw [show X N k = _ from funext (hmode N hN k)]
    exact fits_sum hH (fun h ↦ χ h ((k : ℝ)/N))
      (fun h l ↦ ∑ i, select label c l i*mFourier (a i)
        (fun j ↦ (((k : ℝ)*θ h j+(N : ℝ)/2*v j*((k : ℝ)/N-xstar h)^2 : ℝ) : UnitAddCircle)))
      (fun h ↦ hχb h _) (fun h ↦ hfit _) (fun i j hn ↦ blocks_disjoint hH χ hχi hn _)
  · intro N hN z hz t ht
    simp only [X, mode_poly lp hlp]
    exact hmax _ (by intro i; simp [hz]) N hN t ht

theorem label_sampler {M : ℕ} {p δ : ℝ} (P : LabelPacket M p δ) (hδ : 0<δ) (hδ20 : δ<1/20) :
    ∃ X : (N : ℕ) → Fin N → ℕ → ℂ, ∃ L C : ℝ,
      0≤C ∧ 1-7*δ≤L ∧
      (∀ N : ℕ, 1≤N → ∀ k, Fits M p δ (X N k)) ∧
      Tendsto (fun N : ℕ ↦ (∑ k : Fin N, energy M (X N k))/(N : ℝ)) atTop (𝓝 L) ∧
      ∀ N : ℕ, 1≤N → ∀ z : ℂ, ‖z‖ = 1 → ∀ t∈Set.Icc (0:ℝ) 1,
        ‖(1/(Real.sqrt N : ℂ))*∑ k : Fin N, (poly M (X N k) z)*realPhase (2*Real.pi*t*k)‖≤
          Real.sqrt ((1+δ)^3/(1-δ))+C/N := by
  classical
  let D := P.data
  let a := D.frequency
  let c := D.coefficient
  let v := D.velocity
  let lam (i : P.I) := ∑ j, (a i j : ℝ)*v j
  have hlam0 (i : P.I) : lam i≠0 := D.curvature i
  have hw : 2*∑ i, |lam i|<1 := D.width
  obtain ⟨H,hH,θ,hθ⟩ := Packing.signed_interval_packing_general a D.nonzero
    (fun i j hij t ↦ D.nonparallel j i hij.symm t) (fun i ↦ |lam i|)
    (fun i ↦ abs_pos.mpr (hlam0 i)) hw
  have hθlift (h : Fin H) (j : P.J) : ∃ t : ℝ, (t : UnitAddCircle)=θ h j :=
    QuotientAddGroup.mk_surjective (θ h j)
  choose θr hθr using hθlift
  let A (ei : Bool × P.I) := if ei.1 then a ei.2 else -a ei.2
  let Cc (ei : Bool × P.I) := if ei.1 then c ei.2 else conj (c ei.2)
  have hal (ei : Bool × P.I) : |∑ j, (A ei j : ℝ)*v j|=|lam ei.2| := by
    rcases ei with ⟨e,i⟩
    cases e <;> simp [A,lam,Finset.sum_neg_distrib]
  have hcn (ei : Bool × P.I) : ‖Cc ei‖=‖c ei.2‖ := by
    rcases ei with ⟨e,i⟩
    cases e <;> simp [Cc]
  have henergy : (∑ ei : Bool × P.I, ‖Cc ei‖^2)=2*∑ i, ‖c i‖^2 := by
    simp only [hcn,Fintype.sum_prod_type,Fintype.sum_bool]
    ring
  let label (ei : Bool × P.I) := D.label ei.2
  have hfit (y : P.J → UnitAddCircle) : Fits M p δ
      (fun l ↦ ∑ ei, select label Cc l ei * mFourier (A ei) y) := by
    convert D.fit y using 1
    funext l
    rw [← signed_fourier_sum]
    apply Finset.sum_congr rfl
    rintro ⟨e,i⟩ _
    cases e <;> by_cases he : D.label i = l <;> simp [label,Cc,select,A,a,c,he]
  have hlam (ei : Bool × P.I) : (∑ j, (A ei j : ℝ)*v j)≠0 := by
    have hh : 0 < |∑ j, (A ei j : ℝ)*v j| := by rw [hal]; exact abs_pos.mpr (hlam0 ei.2)
    exact abs_pos.mp hh
  have hwidth (ei : Bool × P.I) : |∑ j, (A ei j : ℝ)*v j|/(H : ℝ)<1 := by
    rw [hal]
    have hh := Finset.single_le_sum (fun i (_ : i∈Finset.univ) ↦ abs_nonneg (lam i)) (Finset.mem_univ ei.2)
    have hHr : (1:ℝ)≤H := by exact_mod_cast hH
    exact lt_of_le_of_lt (div_le_self (abs_nonneg _) hHr) (by linarith)
  have hlift (h : Fin H) (ei : Bool × P.I) :
      (((∑ j, (A ei j : ℝ)*θr h j : ℝ)) : UnitAddCircle)=
        Packing.signedCircle ei.1 (∑ j, a ei.2 j • θ h j) := by
    rcases ei with ⟨e,i⟩
    have hh : (((∑ j, (a i j : ℝ)*θr h j : ℝ)) : UnitAddCircle)=
        ∑ j, a i j • θ h j := by
      change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))) (∑ j, (a i j : ℝ)*θr h j)=_
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← zsmul_eq_mul,map_zsmul]
      change a i j • (θr h j : UnitAddCircle)=_
      rw [hθr]
    cases e <;> simp [A,Packing.signedCircle,Finset.sum_neg_distrib,hh]
  have hpack (h h' : Fin H) (ei ei' : Bool × P.I) (hne : (h,ei)≠(h',ei')) :
      Disjoint (Packing.circleInterval (((∑ j, (A ei j : ℝ)*θr h j : ℝ)) : UnitAddCircle)
        (|∑ j, (A ei j : ℝ)*v j|/H))
      (Packing.circleInterval (((∑ j, (A ei' j : ℝ)*θr h' j : ℝ)) : UnitAddCircle)
        (|∑ j, (A ei' j : ℝ)*v j|/H)) := by
    rw [hlift,hlift,hal,hal]
    apply hθ ei.1 ei'.1 ei.2 ei'.2 h h'
    intro he
    have he1 := congrArg (fun x : Bool × P.I × Fin H ↦ x.1) he
    have he2 := congrArg (fun x : Bool × P.I × Fin H ↦ x.2.1) he
    have he3 := congrArg (fun x : Bool × P.I × Fin H ↦ x.2.2) he
    exact hne (Prod.ext he3 (Prod.ext he1 he2))
  let K := Real.sqrt ((1+δ)^3/(1-δ))
  have hδ1 : δ<1 := by linarith
  have hbudget : 0≤(1+δ)^3/(1-δ) := by positivity
  have hc (ei : Bool × P.I) : ‖Cc ei‖/Real.sqrt |∑ j, (A ei j : ℝ)*v j|≤K := by
    rw [hal,hcn]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (abs_pos.mpr (hlam0 ei.2)))).mpr
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (abs_nonneg _),show K^2=(1+δ)^3/(1-δ) by exact Real.sq_sqrt hbudget]
    exact D.size ei.2
  obtain ⟨X,L,C,hC,hL,hX,hE,hmax⟩ := sample_labels A Cc v hH θr
    label (fun ei ↦ D.label_lt ei.2) hfit hlam hwidth hpack (Real.sqrt_nonneg _) hδ hc
  refine ⟨X,L,C,hC,?_,hX,hE,hmax⟩
  rw [henergy] at hL
  have he := mul_le_mul_of_nonneg_left D.energy (show 0≤1-δ by linarith)
  have hn : 1-7*δ≤(1-δ)*(1-3*δ)^2 := by
    have hp : 0≤δ^2*(15-9*δ) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  exact hn.trans (he.trans hL)

end RankOne
