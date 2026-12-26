module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Integer clocks before and after rescaling

A diagonal subsequence fixes every finite equality or rules it out
eventually. A rescaled relation is weaker than an eventual equality;
the associated subgroups are kept distinct.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter
open scoped Topology

variable {G : Type*} [AddCommGroup G]

structure Dichotomy (h : ℕ → G →+ ℤ) : Prop where
  cases : ∀ a, (∃ k, ∀ᶠ n in atTop, h n a = k) ∨ Tendsto (fun n => h n a) atTop cofinite

/-- A single subsequence works for every combination of heights. -/
theorem extract [Countable G] (h : ℕ → G →+ ℤ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Dichotomy (h ∘ s) := by
  let Q (n : ℕ) (x : G × ℤ) := decide (h n x.1 = x.2)
  obtain ⟨B, s, hs, hc⟩ := CompactSpace.tendsto_subseq Q
  refine ⟨s,hs,⟨?_⟩⟩
  intro a
  have test (k : ℤ) : ∀ᶠ n in atTop, decide (h (s n) a = k) = B (a,k) :=
    (tendsto_pi_nhds.mp hc (a,k)).eventually (show ∀ᶠ v in 𝓝 (B (a,k)), v = B (a,k) by simp [nhds_discrete])
  by_cases he : ∃ k, B (a,k) = true
  · obtain ⟨k,hk⟩ := he
    exact .inl ⟨k, (test k).mono fun _ hn => of_decide_eq_true (hn.trans hk)⟩
  · right
    apply le_cofinite_iff_eventually_ne.mpr
    intro k
    rw [eventually_map]
    exact (test k).mono fun n hn hnk => he ⟨k, hn.symm.trans (decide_eq_true hnk)⟩

variable (h : ℕ → G →+ ℤ)

/-- Combinations of heights that remain finite and eventually constant. -/
def stable : AddSubgroup G where
  carrier := {a | ∃ k : ℤ, ∀ᶠ n in atTop, h n a = k}
  zero_mem' := ⟨0, .of_forall (fun n => map_zero (h n))⟩
  add_mem' := by
    rintro a b ⟨i,hi⟩ ⟨j,hj⟩
    refine ⟨i+j,?_⟩
    filter_upwards [hi,hj] with n hni hnj
    rw [map_add,hni,hnj]
  neg_mem' := by
    rintro a ⟨i,hi⟩
    refine ⟨-i,?_⟩
    filter_upwards [hi] with n hn
    rw [map_neg,hn]

/-- Exact relations among the late heights. -/
def exactRel : AddSubgroup G where
  carrier := {a | ∀ᶠ n in atTop, h n a = 0}
  zero_mem' := .of_forall (fun n => map_zero (h n))
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha,hb] with n hna hnb
    rw [map_add,hna,hnb,add_zero]
  neg_mem' := by
    intro a ha
    filter_upwards [ha] with n hn
    rw [map_neg,hn,neg_zero]

theorem exact_le_stable : exactRel h ≤ stable h := fun _ ha => ⟨0,ha⟩

theorem unique_height {a : G} {i j : ℤ}
    (hi : ∀ᶠ n in atTop, h n a = i) (hj : ∀ᶠ n in atTop, h n a = j) : i = j := by
  obtain ⟨n,hni,hnj⟩ := (hi.and hj).exists
  exact hni.symm.trans hnj

/-- The eventual integer height on the finite locus. -/
def height : stable h →+ ℤ where
  toFun a := a.property.choose
  map_zero' := unique_height h (0 : stable h).property.choose_spec
    (.of_forall fun n => map_zero (h n))
  map_add' a b := by
    apply unique_height h (a+b).property.choose_spec
    filter_upwards [a.property.choose_spec,b.property.choose_spec] with n ha hb
    exact (map_add (h n) a.val b.val).trans (congrArg₂ (· + ·) ha hb)

theorem height_spec (a : stable h) : ∀ᶠ n in atTop, h n a.val = height h a := a.property.choose_spec

theorem height_zero_iff (a : stable h) : height h a = 0 ↔ a.val ∈ exactRel h := by
  constructor
  · intro ha
    exact (height_spec h a).mono fun _ hn => hn.trans ha
  · exact unique_height h (height_spec h a)

def Saturated (L : AddSubgroup G) : Prop := ∀ (b : ℤ), b ≠ 0 → ∀ a, b • a ∈ L → a ∈ L

theorem stable_saturated : Saturated (stable h) := by
  rintro b hb a ⟨k,hk⟩
  obtain ⟨m,hm⟩ := hk.exists
  refine ⟨h m a,?_⟩
  filter_upwards [hk] with n hn
  have he := hn.trans hm.symm
  simp only [map_zsmul, zsmul_eq_mul] at he
  exact mul_left_cancel₀ hb he

theorem exact_saturated : Saturated (exactRel h) := by
  intro b hb a ha
  change ∀ᶠ n in atTop, h n a = 0
  filter_upwards [ha] with n hn
  rw [map_zsmul,zsmul_eq_mul] at hn
  exact (mul_eq_zero.mp hn).resolve_left hb

/-- Scale factors need only tend to zero, not be monotone. -/
def Scales (r : G →+ ℝ) : Prop :=
  ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧
    ∀ a, Tendsto (fun n => s n * (h n a : ℝ)) atTop (𝓝 (r a))

variable {h} {r : G →+ ℝ}

theorem Dichotomy.escape (d : Dichotomy h) {a : G} (ha : a ∉ stable h) :
    Tendsto (fun n => h n a) atTop cofinite := (d.cases a).resolve_left ha

theorem Scales.stable_le (s : Scales h r) : stable h ≤ r.ker := by
  obtain ⟨c,hc,hs⟩ := s
  rintro a ⟨k,hk⟩
  change r a = 0
  have ht := hc.mul (tendsto_const_nhds (x := (k : ℝ)))
  rw [zero_mul] at ht
  exact tendsto_nhds_unique (hs a) (ht.congr' (hk.mono fun n hn => by dsimp; rw [hn]))

theorem Scales.exact_le (s : Scales h r) : exactRel h ≤ r.ker :=
  (exact_le_stable h).trans s.stable_le

theorem clock_saturated (r : G →+ ℝ) : Saturated r.ker := by
  intro b hb a ha
  change r (b • a) = 0 at ha
  rw [map_zsmul,zsmul_eq_mul] at ha
  exact (mul_eq_zero.mp ha).resolve_left (by exact_mod_cast hb)

theorem Scales.subseq (s : Scales h r) {φ : ℕ → ℕ} (hs : StrictMono φ) :
    Scales (h ∘ φ) r := by
  obtain ⟨c,hc,hc'⟩ := s
  exact ⟨c ∘ φ, hc.comp hs.tendsto_atTop, fun a => (hc' a).comp hs.tendsto_atTop⟩

end IET.Clock

end
