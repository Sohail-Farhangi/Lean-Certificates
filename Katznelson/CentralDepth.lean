module
public import NilBohr.NilSystems

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology
open scoped commutatorElement

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {i : ℕ} {x y z : G ⧸ Γ}

def depth (Γ : Subgroup G) (i : ℕ) :=
  (Γ ⊔ (⊤ : Subgroup G).lowerCentralSeries i).topologicalClosure

theorem contains (Γ : Subgroup G) (i : ℕ) : Γ ≤ depth Γ i :=
  le_trans le_sup_left (Subgroup.le_topologicalClosure _)

theorem closed_depth (Γ : Subgroup G) (i : ℕ) : IsClosed (depth Γ i : Set G) :=
  Subgroup.isClosed_topologicalClosure _

theorem next {a γ : G} (ha : a ∈ depth Γ i) (hg : γ ∈ Γ) :
    a⁻¹ * γ * a ∈ depth Γ (i+1) := by
  let f : G → G := fun v => v⁻¹ * γ * v
  have hc : Continuous f := by unfold f; fun_prop
  have h : (↑(Γ ⊔ (⊤ : Subgroup G).lowerCentralSeries i) : Set G) ⊆
      f ⁻¹' (depth Γ (i+1) : Set G) := by
    intro w hw
    obtain ⟨u,hu,t,ht,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hw
    have hγ := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hu) hg) hu
    have hc' : ⁅t⁻¹,u⁻¹*γ*u⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (i+1) := by
      rw [Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ ht) (Subgroup.mem_top _)
    have hl : (⊤ : Subgroup G).lowerCentralSeries (i+1) ≤ depth Γ (i+1) :=
      le_trans le_sup_right (Subgroup.le_topologicalClosure _)
    have hh := (depth Γ (i+1)).mul_mem (hl hc') (contains _ _ hγ)
    rw [commutatorElement_def,inv_inv,inv_mul_cancel_right] at hh
    change (u*t)⁻¹ * γ * (u*t) ∈ depth Γ (i+1)
    rw [mul_inv_rev]
    simpa only [mul_assoc] using hh
  exact closure_minimal h ((closed_depth Γ (i+1)).preimage hc) ha

def Rel (Γ : Subgroup G) (i : ℕ) (x y : G ⧸ Γ) : Prop :=
  ∀ a b : G, (a : G ⧸ Γ) = x → (b : G ⧸ Γ) = y → a⁻¹*b ∈ depth Γ i

theorem Rel.refl (x : G ⧸ Γ) : Rel Γ i x x := by
  intro a b ha hb
  exact contains _ _ (QuotientGroup.eq.mp (ha.trans hb.symm))

theorem Rel.symm (h : Rel Γ i x y) : Rel Γ i y x := by
  intro a b ha hb
  simpa using (depth Γ i).inv_mem (h b a hb ha)

theorem Rel.trans (h : Rel Γ i x y) (k : Rel Γ i y z) : Rel Γ i x z := by
  intro a c ha hc
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  simpa [mul_assoc] using (depth Γ i).mul_mem (h a b ha rfl) (k b c rfl hc)

theorem Rel.smul (h : Rel Γ i x y) (g : G) : Rel Γ i (g • x) (g • y) := by
  intro a b ha hb
  have h₁ : (↑(g⁻¹*a) : G ⧸ Γ) = x := by
    change g⁻¹ • (a : G ⧸ Γ) = x
    rw [ha,inv_smul_smul]
  have h₂ : (↑(g⁻¹*b) : G ⧸ Γ) = y := by
    change g⁻¹ • (b : G ⧸ Γ) = y
    rw [hb,inv_smul_smul]
  simpa [mul_assoc] using h _ _ h₁ h₂

end Katznelson.Steps
end
