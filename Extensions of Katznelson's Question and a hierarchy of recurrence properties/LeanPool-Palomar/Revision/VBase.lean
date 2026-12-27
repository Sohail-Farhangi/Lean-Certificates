module
public import Revision.VTop

/-! Placement supplies the initial link over a one-point base. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function



open Drive Lifting Expressions Witness
variable {A : Type} [Group A] [TopologicalSpace A]
    {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    {T : System X} [Fact (Distal T)] {S : System Y} {π : X → Y} {a b : A}

theorem first_link (h : Place a b) (hi : IsoOver T S π) (hz : Subsingleton Y) :
    (b,(1:E T)) ∈ links a T := by
  obtain ⟨hp,_,ht,d,hd⟩ := hi
  have : CompactSpace (vertical T π) := vertical_compact T π hp
  have : IsTopologicalGroup (vertical T π) := vertical_top hp ht hd
  let g : vertical T π := ⟨step T 1,fun _ => hz.elim _ _⟩
  have he (n : ℕ) : (g^n).val = step T n := by
    induction n with
    | zero =>
      rw [pow_zero,Nat.cast_zero]
      exact ee T (funext T.zero).symm
    | succ n ih =>
      rw [pow_succ,Subgroup.coe_mul,ih,Nat.cast_succ,step_add]
  refine Set.mem_iInter.mpr fun k => mem_closure_iff_nhds.mpr fun W hw => ?_
  obtain ⟨U,hu,V,hv,h'⟩ := mem_nhds_prod_iff.mp hw
  have hv' : Subtype.val ⁻¹' V ∈ 𝓝 (1:vertical T π) := continuous_subtype_val.continuousAt hv
  have hm : ∀ᶠ t in around, g^t ∈ Subtype.val ⁻¹' V :=
    nearly g hv' (show IntegralCentered (fun t => t) from Centered.var)
  obtain ⟨n,hn,ha,hv''⟩ := h.phase_hit hu k (P:=fun t => g^t ∈ Subtype.val ⁻¹' V) hm
  rw [zpow_natCast,Set.mem_preimage,he] at hv''
  exact ⟨_,h' (a:=(a^n,step T n)) ⟨ha,hv''⟩,n,hn.le,rfl⟩

end Katznelson.Hull
end
