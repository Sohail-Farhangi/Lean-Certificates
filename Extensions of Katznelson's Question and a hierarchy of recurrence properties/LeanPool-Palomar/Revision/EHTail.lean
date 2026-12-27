module
public import Revision.EHJointUpper
public import Revision.EHLower

/-! Every finite observable of the binary remote future has zero Shannon entropy rate. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting MeasurableSpace
variable {Z : Process} {A B C : Set Z.Y}

open scoped Classical
variable {P : Type} [Fintype P] [Nonempty P] [MeasurableSpace P] [MeasurableSingletonClass P]
    {f : Z.Y → P}

theorem tail_rate (ha : MeasurableSet A) (hf : Measurable[remote Z A,_] f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, info Z f n ≤ n*ε := by
  obtain ⟨m,hm⟩ := joint_le ha hf (show 0 < ε/3 by linarith)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (info Z (bit A) m / (ε/3)))] with n hn
  have h := cond_lower (Z:=Z) ha (n:=n) (tail_meas hf n (n:=n))
  unfold cost at h
  have hv := (div_le_iff₀ (show 0 < ε/3 by linarith)).mp hn
  change observableEntropy Z.μ (name Z f n) ≤ _
  linarith [hm n]

theorem tail_zero (ha : MeasurableSet A) : ZeroEntropy (tailSystem (Z:=Z) ha) := by
  intro P _ _ _ _ g hg ε he
  let f : Z.Y → P := g
  have hf : Measurable[remote Z A,_] f := hg
  filter_upwards [tail_rate ha hf he] with n hn
  have hh : info (tailSystem (Z:=Z) ha) g n = info Z f n := by
    unfold info observableEntropy
    congr 1
    funext w
    exact tail_real ha ((name_meas (Z:=tailSystem (Z:=Z) ha) hg n) (measurableSet_singleton w))
  rw [hh]
  exact hn

end Katznelson.TailBound
end
