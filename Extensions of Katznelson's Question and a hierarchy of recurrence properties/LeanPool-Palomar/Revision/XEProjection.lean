module
public import Revision.XELines

/-! Possible first-coordinate motions with specified tail coordinates frozen form a closed subgroup. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

variable {I : Type} (u : I → ℤ) (D : Finset I)

def frames (T : System X) [Fact (Distal T)] : Subgroup (Pack T I) where
  carrier := {p | p ∈ symmetries T (lines T u) isClosed_closure ∧ ∀ i ∈ D, p.2 i = 1}
  one_mem' := ⟨one_mem _,fun _ _ => rfl⟩
  mul_mem' {p q} hp hq := ⟨mul_mem hp.1 hq.1,fun i hi =>
    show p.2 i * q.2 i = 1 by rw [hp.2 i hi,hq.2 i hi,one_mul]⟩
  inv_mem' {p} hp := ⟨inv_mem hp.1,fun i hi =>
    show (p.2 i)⁻¹ = 1 by rw [hp.2 i hi,inv_one]⟩

def roots (T : System X) [Fact (Distal T)] : Subgroup (E T) :=
  (frames u D T).map (MonoidHom.fst _ _)

theorem closed_roots : IsClosed (roots u D T : Set (E T)) := by
  have hc : IsClosed (frames u D T : Set (Pack T I)) := by
    change IsClosed (Holds T (lines T u) ∩ {p : Pack T I | ∀ i ∈ D, p.2 i = 1})
    apply (closed_holds isClosed_closure).inter
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const
  exact (hc.isCompact.image continuous_fst).isClosed

theorem in_roots {p : E T} : p ∈ roots u D T ↔
    ∃ q ∈ Holds T (lines T u), (∀ i ∈ D, q.2 i = 1) ∧ q.1 = p := by
  exact ⟨fun ⟨q,hq,h⟩ => ⟨q,hq.1,hq.2,h⟩,fun ⟨q,hq,h,h'⟩ => ⟨q,⟨hq,h⟩,h'⟩⟩


end Katznelson.Progression
end
