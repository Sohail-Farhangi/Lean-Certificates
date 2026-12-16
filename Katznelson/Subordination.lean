module
public import Katznelson.Transport

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss

open scoped Topology Manifold ContDiff
open NilBohr.Malcev
namespace View
variable {n k : ℕ} {V W : View n} {s : Data n k}

def push (V : View n) (x : V.D.G) : V.M.G ⧸ V.M.Γ := ↑(V.D.p x)

theorem push_cont (V : View n) : Continuous V.push :=
  QuotientGroup.continuous_mk.comp V.D.localMap.continuous

theorem push_open (V : View n) : IsOpenMap V.push := by
  let : IsTopologicalGroup V.M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, V.M.E) ∞
  exact QuotientGroup.isOpenMap_coe.comp V.D.localMap.isOpenMap

theorem push_one (V : View n) : V.push 1 = origin V.M := by
  rw [push,map_one]; rfl

theorem push_eq (h : V.Fits s) (g : W.Fits s) {x y : V.D.G} (he : V.push x = V.push y) :
    W.push (bridge V W x) = W.push (bridge V W y) := by
  have hm : x⁻¹ * y ∈ V.D.lattice := by
    change V.D.p (x⁻¹ * y) ∈ V.M.Γ
    rw [map_mul,map_inv]
    exact QuotientGroup.eq.mp he
  have hw := (bridge_grid (W := W) _).mpr hm
  apply QuotientGroup.eq.mpr
  have ht := congrArg W.D.p (bridge_mul h g x (x⁻¹*y))
  rw [mul_inv_cancel_left,map_mul] at ht
  rw [ht,inv_mul_cancel_left]
  exact hw

/-- A small return at the representative forces the requested return,
uniformly in the translating element and in time. -/
theorem subordinate (h : V.Fits s) (g : W.Fits s)
    {U : Set (W.M.G ⧸ W.M.Γ)} (ho : IsOpen U) (hu : origin W.M ∈ U) :
    ∃ j : ℕ, ∀ (v : V.D.G) (t : ℕ),
    (↑((V.D.p v * V.D.b)^t) : V.M.G ⧸ V.M.Γ) ∈ ball V.M (1/((j:ℝ)+1)) →
    (↑((W.D.p (bridge V W v) * W.D.b)^t) : W.M.G ⧸ W.M.Γ) ∈ U := by
  let O := (W.push ∘ bridge V W) ⁻¹' U
  have hO : IsOpen O := ho.preimage (W.push_cont.comp (bridge V W).continuous)
  have he : origin V.M ∈ V.push '' O := by
    refine ⟨1,?_,V.push_one⟩
    change W.push (bridge V W 1) ∈ U
    rwa [bridge_one h g,W.push_one]
  obtain ⟨j,hj⟩ := small_ball (V.push_open O hO) he
  refine ⟨j,?_⟩
  intro v t ht
  obtain ⟨x,hx,hh⟩ := hj ht
  rw [← V.D.orbit_proj] at hh
  have hq := push_eq h g hh
  rw [bridge_orbit h g] at hq
  rw [← W.D.orbit_proj]
  change W.push (W.D.orbit (bridge V W v) t) ∈ U
  rw [← hq]
  exact hx

end View

end Katznelson.Flag
end
