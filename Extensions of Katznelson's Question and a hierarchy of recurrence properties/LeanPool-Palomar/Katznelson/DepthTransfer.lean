module
public import Katznelson.DepthClosed
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {i : ℕ} {x y z : G ⧸ Γ}

abbrev Quad (Γ : Subgroup G) := ((G ⧸ Γ) × (G ⧸ Γ)) × ((G ⧸ Γ) × (G ⧸ Γ))

def Linked (Γ : Subgroup G) (i : ℕ) (p : Quad Γ) :=
  ∀ a b c d : G, (a : G ⧸ Γ) = p.1.1 → (b : G ⧸ Γ) = p.1.2 →
    (c : G ⧸ Γ) = p.2.1 → (d : G ⧸ Γ) = p.2.2 →
    (a⁻¹*b)⁻¹*(c⁻¹*d) ∈ depth Γ i

theorem closed_linked (Γ : Subgroup G) (i : ℕ) : IsClosed {p | Linked Γ i p} := by
  let π := (QuotientGroup.mk : G → G ⧸ Γ)
  have ho : IsOpenMap π := QuotientGroup.isOpenMap_coe
  have hh := all_lifts_closed ((ho.prodMap ho).prodMap (ho.prodMap ho))
    (P := fun p : (G × G) × G × G =>
      (p.1.1⁻¹*p.1.2)⁻¹*(p.2.1⁻¹*p.2.2) ∈ depth Γ i)
    ((closed_depth Γ i).preimage (by fun_prop))
  convert hh using 1
  ext ⟨⟨x,y⟩,z,w⟩
  simp [Linked,π,Prod.forall]

theorem Rel.linked (h : Rel Γ i x y) (g : G) :
    Linked Γ (i+1) ((x,y),(g • x,g • y)) := by
  intro a b c d ha hb hc hd
  have hc' : (c : G ⧸ Γ) = (↑(g*a) : G ⧸ Γ) := hc.trans (congrArg (g • ·) ha.symm)
  have hd' : (↑(g*b) : G ⧸ Γ) = d := (congrArg (g • ·) hb).trans hd.symm
  have he := next (h a b ha hb) (QuotientGroup.eq.mp hc')
  have hh := (depth Γ (i+1)).mul_mem he (contains _ _ (QuotientGroup.eq.mp hd'))
  convert hh using 1
  group

theorem Linked.diagonal {w : G ⧸ Γ} (h : Linked Γ i ((x,x),(y,w))) : Rel Γ i y w := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  intro c d hc hd
  simpa using h a a c d rfl rfl hc hd

end Katznelson.Steps
end
