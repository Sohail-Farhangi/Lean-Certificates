module
public import Revision.VLift
public import Revision.VLinks

/-! The graph induction step on the topological side, without a structural theorem. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function



open Drive Lifting
variable {A D : Type} [Group A] [TopologicalSpace A] [SeparatelyContinuousMul A]
    [Group D] {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    {T : System X} [Fact (Distal T)] {S : System Y} {π : X → Y} {a b : A}

theorem next_link (hi : IsoOver T S π) {φ : D →* A}
    (h : ∀ d, (φ d,(1:E S)) ∈ links a S) (hj : Pairs φ b) :
    (b,(1:E T)) ∈ links a T := by
  obtain ⟨hp,_,ht,d,hd⟩ := hi
  have : CompactSpace (vertical T π) := vertical_compact T π hp
  have : IsTopologicalGroup (vertical T π) := vertical_top hp ht hd
  let R := fun g (p : vertical T π) => (g,p.val) ∈ links a T
  have hc : IsClosed {z : A × vertical T π | R z.1 z.2} :=
    (links_closed a T).preimage
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact graph_link (R:=R) hc (fun _ _ _ _ hu hv => link_mul a T hu hv)
    (fun i => vertical_lift hp ht (h i)) hj

end Katznelson.Hull
end
