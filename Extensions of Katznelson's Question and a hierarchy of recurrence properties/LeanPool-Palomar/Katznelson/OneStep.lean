module
public import Katznelson.FlatModel
public import Katznelson.BohrPoint
public import Katznelson.StepsStrict

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

open Skew NilBohr.NilSystems
open scoped Manifold ContDiff

theorem flat_lie (k : ℕ) :
    ∃ _ : ChartedSpace (V k) (Multiplicative (V k)),
      LieGroup 𝓘(ℝ, V k) ∞ (Multiplicative (V k)) := by
  apply NilBohr.Malcev.lie_of_open (MonoidHom.id _) (Homeomorph.refl _).isLocalHomeomorph (unwrap k)
  · exact contDiff_fst.add contDiff_snd
  · exact contDiff_id.neg
  intro g
  exact ⟨MonoidHom.id _,fun x => by simp [mul_comm g],contDiff_id⟩

theorem point_bohr {R : Set ℕ} (h : PointTest 1 R) : Bohr R := by
  intro k _ ε he a
  obtain ⟨_,hL⟩ := flat_lie k
  let : DiscreteTopology (integer k) := integer_discrete _
  let : CompactSpace (X k) := flatCompact _
  obtain ⟨g,hg⟩ := (flatQuotient k).surjective a
  let M : Nilrotation := { E := V k, G := Multiplicative (V k), Γ := integer k, g := g }
  let U : Set (X k) := {x | ‖flatModel k x‖ < ε}
  have ho : IsOpen U := isOpen_lt (flatModel k).continuous.norm continuous_const
  have hz : (↑(1:Multiplicative (V k)) : X k) ∈ U := by
    change ‖flatBase (↑(1:Multiplicative (V k)) : X k)‖ < ε
    rw [flatBase_mk,show angle (1:Multiplicative (V k)) = 0 by ext i; simp [angle],norm_zero]
    exact he
  have hc := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr
    (CommGroup.nilpotencyClass_le_one (G := Multiplicative (V k)))
  obtain ⟨n,hn,hp,ht⟩ := h M hc _ U ho hz
  refine ⟨n,hn,hp,?_⟩
  change ‖flatBase (↑(g^n*1) : X k)‖ < ε at ht
  rw [mul_one,flatBase_mk] at ht
  intro i
  rw [← hg]
  have hh := (pi_norm_lt_iff he).mp ht i
  simpa only [angle,toAdd_pow,Pi.smul_apply,AddCircle.coe_nsmul] using hh

theorem nil_chain : {R | Bohr R} = {D | PointTest 1 D} ∧
    ∀ s : ℕ, 1 ≤ s → {D | PointTest (s+1) D} ⊂ {D | PointTest s D} :=
  ⟨Set.ext fun _ => ⟨bohr_point,point_bohr⟩,fun s _ => strict s⟩

end Katznelson.Steps
end
