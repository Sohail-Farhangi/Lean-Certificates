module

public import NilBohr.CubePairs
public import NilBohr.Routes

/-! # Finite sums, characteristic factors and piecewise syndeticity

A finite Hales-Jewett argument applied to colors recording a residue and
an orbit visit handles all positive powers in the pair criterion.
-/

@[expose] public section
namespace NilBohr
open Function Set TopologicalSpace SyndeticReturns ProLimits TestFactor NilSystems

variable {X Y : Type} [TopologicalSpace X] {T : X ≃ₜ X}

theorem FiniteSumsTo.colored {x y : X} (h : FiniteSumsTo T x y)
    (U : Set X) (ho : IsOpen U) (hy : y ∈ U) {κ : Type} [Finite κ]
    (c : ℕ → κ) (ℓ : ℕ) :
    ∃ d : ℕ, 0 < d ∧ T^[d] x ∈ U ∧ ∃ a : ℕ, ∀ j : ℕ, j ≤ ℓ → c (a + j*d) = c a := by
  classical
  obtain ⟨ι, inst, hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin (ℓ + 1)) κ
  let _ : Fintype ι := inst
  let e := Fintype.equivFin ι
  obtain ⟨v, hv, hsum⟩ := h U ho hy (Fintype.card ι)
  let w : ι → ℕ := fun i => v (e i)
  obtain ⟨L, color, hL⟩ := hι (fun u => c (∑ i, (u i).val * w i))
  let I := Finset.univ.filter (fun i => L.idxFun i = none)
  have hI : I.Nonempty := by
    obtain ⟨i, hi⟩ := L.proper
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let d := ∑ i ∈ I, w i
  let a := ∑ i, ((L.idxFun i).map Fin.val).getD 0 * w i
  have hmono (j : ℕ) (hj : j ≤ ℓ) : c (a + j * d) = color := by
    rw [show a + j*d = ∑ i, (L ⟨j, Nat.lt_succ_of_le hj⟩ i).val * w i from
      (weighted_sum L w ⟨j, Nat.lt_succ_of_le hj⟩).symm]
    exact hL _
  have hd : 0 < d := Finset.sum_pos (fun i _ => hv (e i)) hI
  have hbase : c a = color := by simpa using hmono 0 (Nat.zero_le _)
  refine ⟨d, hd, ?_, a, fun j hj => (hmono j hj).trans hbase.symm⟩
  simpa only [Finset.sum_map, e.coe_toEmbedding, d, w] using
    hsum (I.map e.toEmbedding) hI.map

theorem FiniteSumsTo.colored_power {x y : X} (h : FiniteSumsTo T x y)
    (U : Set X) (ho : IsOpen U) (hy : y ∈ U) (q : ℕ) (hq : 0 < q)
    {κ : Type} [Finite κ] (c : ℕ → κ) (ℓ : ℕ) :
    ∃ d : ℕ, 0 < d ∧ T^[q*d] x ∈ U ∧ ∃ a : ℕ, ∀ j : ℕ, j ≤ ℓ → c (a + j*d) = c a := by
  let c' : ℕ → Fin q × κ := fun n => (⟨n % q, Nat.mod_lt _ hq⟩, c (n/q))
  obtain ⟨b, hb, hx, a, hc⟩ := h.colored U ho hy c' (ℓ+1)
  have he : (a + b) % q = a % q := by
    simpa only [one_mul] using congrArg (fun p => p.1.val) (hc 1 (by omega))
  have hd : q ∣ b := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact Nat.ModEq.add_left_cancel' a (by rw [Nat.add_zero]; exact he)
  obtain ⟨d,rfl⟩ := hd
  refine ⟨d, Nat.pos_of_mul_pos_left hb, hx, a/q, fun j hj => ?_⟩
  have he' := congrArg Prod.snd (hc j (by omega))
  change c ((a + j * (q*d)) / q) = c (a/q) at he'
  rwa [← Nat.mul_assoc, Nat.mul_comm j q, Nat.mul_assoc, Nat.add_mul_div_left _ _ hq] at he'

theorem fiber_of_sums {π : X → Y} (h : ∀ x y, π x = π y → FiniteSumsTo T x y) :
    FiberRecurrence T π := by
  classical
  intro x y hxy U ho hy q hq Z _ _ _ R hm V hv hn ℓ
  let W (n : ℕ) := ((R : Z → Z)^[n]) ⁻¹' V
  have hW : (univ : Set Z) ⊆ ⋃ n, W n := by
    intro z _
    obtain ⟨n, _, hh⟩ := hm z V hv hn
    exact mem_iUnion.mpr ⟨n, hh⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover W
    (fun n => hv.preimage (R.continuous.iterate _)) hW
  obtain ⟨z, _⟩ := hn
  have hchoice : ∀ n : ℕ, ∃ i : ↥F, R^[n] z ∈ W i.val := by
    intro n
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (hF (mem_univ (R^[n] z)))
    exact ⟨⟨i, hi⟩, hi'⟩
  choose c hc using hchoice
  obtain ⟨d,hd,hx,a,hmono⟩ := (h x y hxy).colored_power U ho hy q hq c ℓ
  refine ⟨d, ⟨hd, R^[(c a).val + a] z, fun j hj => ?_⟩, hx⟩
  have ht := hc (a + j*d)
  rw [hmono j hj] at ht
  change R^[(c a).val] (R^[a + j*d] z) ∈ V at ht
  rw [← iterate_add_apply] at ht ⊢
  rwa [show j*d + ((c a).val + a) = (c a).val + (a + j*d) by omega]

/-- A purely pairwise separation property. No return set downstairs occurs
in the statement. -/
def CubeSeparation (K : SystemClass) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
    [Nonempty Z] (R : Z ≃ₜ Z), ForwardMinimal R →
      ∀ x y, Same K R x y → FiniteSumsTo R x y

theorem CubeSeparation.lift (h : CubeSeparation ArithmeticSystem) : ArithmeticLifting := by
  intro Z W _ _ _ _ _ _ _ R Q π hm hf he
  exact (fiber_of_sums (fun x y e => h Z R hm x y ((he x y).mp e))).linearLifting
    hm hf.cont hf.onto

theorem CubeSeparation.characteristic {K : SystemClass} (h : CubeSeparation K) :
    Characteristic K := by
  intro Z W _ _ _ _ _ _ _ R Q π hm hf
  refine (fiber_of_sums (T := R) (π := π) ?_).linearLifting hm hf.cont hf.onto
  intro x y he
  apply h Z R hm
  intro A
  obtain ⟨g, _, hg⟩ := hf.maximal _ A.stage.T A.p A.map (isPro_of_mem A.belongs)
  exact (congrFun hg x).trans ((congrArg g he).trans (congrFun hg y).symm)

end NilBohr
