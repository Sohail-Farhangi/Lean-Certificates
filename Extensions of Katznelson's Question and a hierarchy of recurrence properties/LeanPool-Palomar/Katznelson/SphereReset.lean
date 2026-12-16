module
public import Katznelson.Angles
public import Katznelson.QuotientDescent

/-! Explicit cyclic-equivariant map S³ → S³ of weight m at level m²,
together with a contraction. No degree computation is required. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sphere
open Spin

theorem balanced_rot (m : ℕ) (a : Torus) (ha : (m*m) • a = 0) (x : Params) :
    chart.balanced m (shiftPhase a x) = rot (m • a) * chart.balanced m x := by
  have hw : chart.wind m (shiftPhase a x) = rot (m • a) * chart.wind m x := by
    let y : Params := (x.1,m • x.2.1,m • x.2.2)
    change chart.q x.1 (m • (a+x.2.1)) (m • (a+x.2.2)) = _
    rw [smul_add,smul_add]
    exact flatten_shift _ y
  have hc : chart.correction m (shiftPhase a x) = chart.correction m x := by
    simp [Surface.correction,Mixed.skew,shiftPhase,smul_add,ha]
  rw [Surface.balanced,Surface.balanced,hw,hc,mul_assoc]

structure Reset (m : ℕ) where
  h : Time → Spin → Spin
  cont : Continuous (Function.uncurry h)
  stop : ∀ x, h 1 x = 1
  equiv : ∀ a : Torus, (m*m) • a = 0 → ∀ x, h 0 (rot a * x) = rot (m • a) * h 0 x

theorem reset_exists (m : ℕ) : Nonempty (Reset m) := by
  obtain ⟨F,hF,h₀,h₁,he⟩ := chart.contract m chart_one
  let π (x : Time × Params) := (x.1,flatten x.2)
  have hp : Continuous π := continuous_fst.prodMk (flatten_cont.comp continuous_snd)
  have hs : Function.Surjective π := by
    rintro ⟨t,q⟩
    obtain ⟨x,rfl⟩ := flatten_onto q
    exact ⟨(t,x),rfl⟩
  let f (x : Time × Params) := F x.1.val x.2
  have hc : Continuous f := hF.comp (continuous_fst.subtype_val.prodMk continuous_snd)
  have hres (x y) (h : π x = π y) : f x = f y := by
    have hxy := congrArg Prod.fst h
    change x.1 = y.1 at hxy
    unfold f
    rw [hxy]
    exact he _ _ _ (flatten_fiber _ _ (congrArg Prod.snd h))
  obtain ⟨g,hg,heq⟩ := compact_descent hp hs hc hres
  have hstart (x : Params) : g (0,flatten x) = chart.balanced m x :=
    (heq (0,x)).trans (h₀ x)
  refine ⟨⟨Function.curry g,hg,?_,?_⟩⟩
  · intro q
    obtain ⟨x,rfl⟩ := flatten_onto q
    exact (heq (1,x)).trans (h₁ x)
  intro a ha q
  obtain ⟨x,rfl⟩ := flatten_onto q
  change g (0,rot a * flatten x) = rot (m • a) * g (0,flatten x)
  rw [← flatten_shift,hstart,hstart]
  exact balanced_rot m a ha x

end Katznelson.Sphere
end
