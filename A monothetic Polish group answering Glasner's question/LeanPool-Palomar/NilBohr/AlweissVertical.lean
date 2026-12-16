module

public import NilBohr.AlweissTowerMinimal
public import NilBohr.AlweissSeparation

/-!
# Integer relations on vertical increments of eigenfunctions

Inside a minimal subsystem, the vertical shifts and the increments of a
circle-valued eigenfunction form a closed subgroup of the two-torus. A
separating character yields the required relation. This works without
deciding whether the vertical stabilizer is finite or the whole circle.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss

open Set Function

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

def Vertical (g : Z → X) (τ : UnitAddCircle → X → X) (f : Z → UnitAddCircle)
    (m n : ℤ) : Prop :=
  ∀ a z y, τ a (g z) = g y → m • (f y - f z) = n • a

variable [CompactSpace Z] [T2Space X] {R : Z ≃ₜ Z} {T : X ≃ₜ X} {g : Z → X}

theorem vertical_relation (hg : Submodel R T g) (z₀ : Z) (τ : UnitAddCircle → X → X)
    (hτ : Continuous (uncurry τ)) (h0 : ∀ x, τ 0 x = x)
    (hadd : ∀ a b x, τ (a+b) x = τ a (τ b x)) (ht : ∀ a x, τ a (T x) = T (τ a x))
    {f : Z → UnitAddCircle} (hf : Continuous f)
    {u : UnitAddCircle} (he : ∀ z, f (R z) = f z + u) :
    ∃ m n : ℤ, m ≠ 0 ∧ Vertical g τ f m n := by
  let K := range (fun z => (g z, f z))
  have hK : IsClosed K := (isCompact_range (hg.cont.prodMk hf)).isClosed
  let G (b : Fin 2 → UnitAddCircle) (z : Z) := (τ (b 0) (g z), f z + b 1)
  have hG (b : Fin 2 → UnitAddCircle) : Continuous (G b) :=
    (hτ.comp (continuous_const.prodMk hg.cont)).prodMk (hf.add continuous_const)
  have hall (b : Fin 2 → UnitAddCircle) (z : Z) (hz : G b z ∈ K) : ∀ y, G b y ∈ K := by
    have hinv : MapsTo R (G b ⁻¹' K) (G b ⁻¹' K) := by
      intro y hy
      obtain ⟨w, hw⟩ := hy
      have h1 : g w = τ (b 0) (g y) := congrArg Prod.fst hw
      have h2 : f w = f y + b 1 := congrArg Prod.snd hw
      refine ⟨R w, Prod.ext ?_ ?_⟩
      · change g (R w) = τ (b 0) (g (R y))
        rw [hg.intertwines, hg.intertwines, ht, h1]
      · change f (R w) = f (R y) + b 1
        rw [he, he, h2, add_right_comm]
    intro y
    by_contra h
    obtain ⟨n, _, hn⟩ := hg.minimal z _ (hK.preimage (hG b)).isOpen_compl ⟨y, h⟩
    exact hn (hinv.iterate n hz)
  let H : AddSubgroup (Fin 2 → UnitAddCircle) := {
    carrier := {b | G b z₀ ∈ K}
    zero_mem' := ⟨z₀, by simp [G, h0]⟩
    add_mem' := by
      intro b c hb hc
      obtain ⟨w, hw⟩ := hall c z₀ hc z₀
      obtain ⟨v, hv⟩ := hall b z₀ hb w
      have h1 : g w = τ (c 0) (g z₀) := congrArg Prod.fst hw
      have h2 : f w = f z₀ + c 1 := congrArg Prod.snd hw
      refine ⟨v, hv.trans ?_⟩
      simp only [G, h1, h2, Pi.add_apply, hadd, add_assoc, add_comm (c 1) (b 1)]
    neg_mem' := by
      intro b hb
      obtain ⟨w, hw⟩ := hall b z₀ hb z₀
      have h1 : g w = τ (b 0) (g z₀) := congrArg Prod.fst hw
      have h2 : f w = f z₀ + b 1 := congrArg Prod.snd hw
      apply hall (-b) w _ z₀
      exact ⟨z₀, by simp [G, h1, h2, ← hadd, h0]⟩ }
  have hc : IsClosed (H : Set (Fin 2 → UnitAddCircle)) := by
    have h0c : Continuous (fun b : Fin 2 → UnitAddCircle => b 0) := continuous_apply _
    have h1c : Continuous (fun b : Fin 2 → UnitAddCircle => b 1) := continuous_apply _
    have hg' : Continuous (fun b : Fin 2 → UnitAddCircle => G b z₀) :=
      (hτ.comp (h0c.prodMk (continuous_const (y := g z₀)))).prodMk
        ((continuous_const (y := f z₀)).add h1c)
    exact hK.preimage hg'
  let c : UnitAddCircle := ((1/2 : ℝ) : UnitAddCircle)
  have hne : c ≠ 0 := by
    intro hc'
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hc'
    rw [zsmul_eq_mul, mul_one] at hn
    have hlt : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    have hgt : 0 < n := by exact_mod_cast (show 0 < (n : ℝ) by linarith)
    omega
  let b : Fin 2 → UnitAddCircle := ![0, c]
  have hb : b ∉ H := by
    intro h
    obtain ⟨w, hw⟩ := hall b z₀ h z₀
    have h1 : g w = τ 0 (g z₀) := congrArg Prod.fst hw
    have h2 : f w = f z₀ + c := congrArg Prod.snd hw
    rw [h0] at h1
    rw [hg.inj h1] at h2
    exact hne (add_left_cancel (h2.symm.trans (add_zero _).symm))
  obtain ⟨w, hw, hne'⟩ := separate H hc b hb
  refine ⟨w 1, - w 0, ?_, ?_⟩
  · intro h
    exact hne' (by simp [Fin.sum_univ_two, b, h])
  intro a z y hy
  let d : Fin 2 → UnitAddCircle := ![a, f y - f z]
  have hd : d ∈ H := by
    apply hall d z _ z₀
    exact ⟨y, by simp [G, d, hy]⟩
  have h := hw d hd
  rw [Fin.sum_univ_two] at h
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right h

end NilBohr.Alweiss
