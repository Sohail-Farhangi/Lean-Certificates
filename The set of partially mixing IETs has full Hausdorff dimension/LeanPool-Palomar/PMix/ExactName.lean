module

public import PMix.PastName
public import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Exact agreement across one return section forces a constant symbol -/
@[expose] public section
noncomputable section
open PMix.Rauzy Set Filter
open scoped Topology Classical
namespace PMix.Cuts

theorem constant_on_interval {S : Set ℝ} (hS : IsPreconnected S)
    {F : ℝ → ℝ} (h : ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, F y = F x)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : F x = F y := by
  let g := fun t ↦ if F t = F y then (0:ℕ) else 1
  have hc : ContinuousOn g S := by
    intro z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [h z hz] with u hu
    simp only [g,hu]
  simpa [g] using hS.constant hc hx hy

namespace Clock
variable {d : ℕ} {p : Rows (Fin d)} {x : Fin d → ℝ} {h : Fin d → ℕ}
    {T f : ℝ → ℝ} (C : Clock p x h T f) {n a : ℕ}

/-- Compare symbol a in the future of a base point with symbol n-a
in its past. A failure has a witness on an actual old floor. -/
def Agrees (p : Rows (Fin d)) (x : Fin d → ℝ) (h : Fin d → ℕ)
    (T f : ℝ → ℝ) (n a : ℕ) :=
  ∀ y, Inside p x h T y → T^[n-a] y ∈ base x → f (T^[n] y) = f y

include C in
theorem locally (hf : FreeCuts p x) (ha : a < n) (hg : Agrees p x h T f n a)
    (t : ℝ) (ht : t ∈ base x) :
    ∀ᶠ u in 𝓝[base x] t, f (T^[a] u) = f (T^[a] t) := by
  let L := 𝓝[base x] t
  let Δ := fun u ↦ u-t
  have hd : Tendsto Δ L (𝓝 0) := by
    simpa only [sub_self, id_eq] using
      (show Tendsto id L (𝓝 t) from tendsto_id.mono_left nhdsWithin_le_nhds).sub_const t
  have hL : ∀ᶠ u in L, u ∈ base x := self_mem_nhdsWithin
  by_cases hr : Ahead p x t ∨ t = 0
  · have he : Ahead p x t ∨ ∀ᶠ r in map Δ L, 0 ≤ r := by
      rcases hr with hr|h₀
      · exact .inl hr
      exact .inr (eventually_map.mpr (hL.mono fun u hu ↦ sub_nonneg.mpr (h₀.le.trans hu.1)))
    have h := eventually_map.mp (C.forward a ht (L:=map Δ L) hd he)
    simpa only [Δ,add_sub_cancel] using h
  obtain ⟨hn,hne⟩ := not_or.mp hr
  obtain ⟨b,hb⟩ := C.backward (n-a) (by omega) ht (ht.1.lt_of_ne (Ne.symm hne))
    ((dichotomy hf t).resolve_left hn)
  have he : ∀ᶠ u in L, f (T^[a] u) = b := by
    filter_upwards [hd.eventually hb,hL] with u hu hu'
    obtain ⟨y,hy,heq,hb'⟩ := hu
    rw [show t+Δ u = u from add_sub_cancel _ _] at heq
    have hh := hg y hy (heq.symm ▸ hu')
    conv_lhs at hh => rw [← Nat.add_sub_of_le ha.le,Function.iterate_add_apply,heq]
    exact hh.trans hb'
  have ht' := mem_of_mem_nhdsWithin ht he
  exact he.mono fun _ hu ↦ hu.trans ht'.symm

include C in
theorem constant (hf : FreeCuts p x) (ha : a < n) (hg : Agrees p x h T f n a)
    {t u : ℝ} (ht : t ∈ base x) (hu : u ∈ base x) : f (T^[a] t) = f (T^[a] u) :=
  constant_on_interval isPreconnected_Ico (F:=fun t ↦ f (T^[a] t))
    (C.locally hf ha hg) ht hu

end Clock
end PMix.Cuts
