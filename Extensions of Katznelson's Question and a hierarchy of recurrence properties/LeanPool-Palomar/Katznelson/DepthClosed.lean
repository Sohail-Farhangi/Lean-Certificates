module
public import Katznelson.CentralDepth

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {i : ℕ} {x y z : G ⧸ Γ}

theorem all_lifts_closed {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsOpenMap f) {P : A → Prop} (hc : IsClosed {x | P x}) :
    IsClosed {y | ∀ x, f x = y → P x} := by
  have h : {y | ∀ x, f x = y → P x} = (f '' {x | P x}ᶜ)ᶜ := by
    ext y
    simp only [mem_ofPred,mem_compl_iff,mem_image,not_exists,not_and]
    exact forall_congr' fun x => by tauto
  rw [h]
  exact (hf _ hc.isOpen_compl).isClosed_compl

theorem closed_rel (Γ : Subgroup G) (i : ℕ) :
    IsClosed {p : (G ⧸ Γ) × (G ⧸ Γ) | Rel Γ i p.1 p.2} := by
  let π := (QuotientGroup.mk : G → G ⧸ Γ)
  have ho : IsOpenMap π := QuotientGroup.isOpenMap_coe
  have hh := all_lifts_closed (ho.prodMap ho)
    (P := fun p : G × G => p.1⁻¹ * p.2 ∈ depth Γ i)
    ((closed_depth Γ i).preimage (continuous_fst.inv.mul continuous_snd))
  convert hh using 1
  ext ⟨x,y⟩
  simp [Rel,π,Prod.forall]

end Katznelson.Steps
end
