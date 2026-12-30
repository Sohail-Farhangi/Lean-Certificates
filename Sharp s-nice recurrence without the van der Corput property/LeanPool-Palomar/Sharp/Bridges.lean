module

public import Sharp.Statements
public import Sharp.BlockStatements
public import Sharp.Consequences
public import Sharp.BooleanMain

/-! # Bridges from the proof library to the independent formulations -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

theorem paper_pairs {n : ℕ} (B : Finset (Cube n)) (d : ℕ) : Paper.pairs B d = within B d := by
  ext ⟨x,y⟩
  unfold Paper.pairs within edges
  rw [Finset.mem_filter,Finset.mem_product,Finset.mem_filter,Finset.mem_filter,
    distH_eq,Paper.distance, and_comm, and_assoc]
  simp

theorem paper_prob {n : ℕ} (B : Finset (Cube n)) (d : ℕ) :
    Paper.probability B d = edgeProb B d := by
  rw [Paper.probability, paper_pairs]
  rfl

def Paper.GoodBlock.toBlock (b : Paper.GoodBlock) : Block where
  n := b.n
  d := b.d
  p := b.p
  err := b.ε
  dp := b.dp
  dn := b.dn
  ev := b.even
  big := b.big
  dist := b.radius
  error := b.error
  lower := fun B => by rw [← paper_prob]; exact b.bound B

def Paper.Primes.toModuli {n : ℕ} (m : Paper.Primes n) : Moduli n :=
  ⟨m.q,m.prime,m.big,m.inj⟩

theorem paper_vdc {R : Set ℕ} : Paper.vdc R → VdC R := by
  intro h μ hm hz
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr (h μ hm hz)

theorem paper_sharp {s : ℝ} {R : Set ℕ} (h : 0 ∉ R) (he : Extremal R s) : Paper.sharp R s :=
  ⟨h,fun t => nice_iff_image.symm.trans (he.1 t),fun e => he.2.1 (paper_vdc e),he.2.2⟩

theorem action_acts {G X : Type} [AddGroup G] [MeasurableSpace X] {μ : Measure X}
    (S : Action G μ) : Paper.acts μ S.T := ⟨S.zero,S.add,S.mp⟩

def makeAction {G X : Type} [AddGroup G] [MeasurableSpace X]
    {μ : Measure X} {T : G → X → X} (h : Paper.acts μ T) : Action G μ :=
  ⟨T,h.1,h.2.1,h.2.2⟩

theorem group_infinite {G : Type} [AddGroup G] {R : Set G} {s : ℝ}
    (h : GroupNice R s) : R.Infinite := by
  let μ := Measure.dirac (0:ℝ)
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let S : Action G μ := ⟨fun _ => id,fun _ => rfl,fun _ _ _ => rfl,
    fun _ => MeasurePreserving.id μ⟩
  intro hf
  obtain ⟨g,hg,e,_⟩ := h μ S Set.univ MeasurableSet.univ (by simp) 0 (by simp) R hf
  exact e hg

theorem paper_group_iff {R : Set BoolGroup} {s : ℝ} :
    Paper.nice₂ R s ↔ GroupNice R s := by
  constructor
  · rintro ⟨hi,h⟩ X m b μ p S A hA ha
    apply (returns_iff R _ (fun _ => measureReal_nonneg) (fun _ => prob_le_one _)).mpr
    exact ⟨hi.cofinite_inf_principal_neBot,h μ S.T (action_acts S) A hA ha⟩
  · intro h
    refine ⟨group_infinite h,?_⟩
    intro X m b μ p T hT A hA ha
    exact ((returns_iff R _ (fun _ => measureReal_nonneg) (fun _ => prob_le_one _)).mp
      (h μ (makeAction hT) A hA ha)).2

theorem paper_sharp₂ {R : Set BoolGroup} {s : ℝ} (h : 0 ∉ R) (he : BooleanExtremal R s) :
    Paper.sharp₂ R s := by
  obtain ⟨ht,hv,μ,hμ,S,f,hw⟩ := he
  refine ⟨h,fun t => paper_group_iff.trans (ht t),?_,SignSpace,inferInstance,
    inferInstance,μ,hμ,S.T,f,action_acts S,hw.bounded,hw.L2,hw.norm,hw.mean,hw.pos,hw.vanish⟩
  intro e
  apply hv
  intro X m b ν p U
  exact e ν U.T (action_acts U)

end Sharp
