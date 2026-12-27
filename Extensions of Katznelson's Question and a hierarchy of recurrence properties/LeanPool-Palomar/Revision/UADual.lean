module
public import Revision.UAGenerate
public import Revision.UASigned

/-! Recovering a lattice field from all the finite-coordinate equations it satisfies. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Jets
variable {A : Register} {J : Type} [Fintype J]

theorem readout (ψ : M A J →ₗ[ℝ] ℝ) : eval (fun a j => ψ (atom a j)) = ψ :=
  eq_on _ _ fun _ _ => on_atom _ _ _

theorem restrict_eval {D : Type} [Fintype D] (f : D → A.Row)
    (φ : (D → J → ℝ) →ₗ[ℝ] ℝ) :
    ∃ b : M A J, ∀ v : Field A J, eval v b = φ (fun i => v (f i)) := by
  classical
  let g := fun (i : D) (j : J) => φ (Pi.single i (Pi.single j 1))
  refine ⟨∑ i, ∑ j, g i j • atom (f i) j,?_⟩
  intro v
  rw [map_sum,← Finset.univ_sum_single (fun i => v (f i)),map_sum]
  apply Finset.sum_congr rfl
  intro i _

  let e : (J → ℝ) →ₗ[ℝ] (D → J → ℝ) := LinearMap.single ℝ (fun _ : D => J → ℝ) i
  change _ = φ (e (v (f i)))
  rw [← Finset.univ_sum_single (v (f i)),map_sum e,map_sum φ,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have eq : Pi.single j (v (f i) j) = v (f i) j • (Pi.single j 1 : J → ℝ) := by
    rw [← Pi.single_smul]; simp
  rw [map_smul,on_atom,eq,map_smul e,map_smul φ]
  exact mul_comm (g i j) (v (f i) j)

def Determined (V : Submodule ℝ (Field A J)) :=
  ∀ u, (∀ F : Set A.Row, F.Finite → ∃ v ∈ V, ∀ a ∈ F, v a = u a) → u ∈ V

theorem in_space (V : Submodule ℝ (Field A J)) (hv : Invariant (V : Set (Field A J)))
    (hd : Determined V) (u : Field A J) (h : ∀ b ∈ ann V hv, eval u b = 0) :
    u ∈ V := by
  apply hd
  intro F hf
  let _ : Fintype F := hf.fintype
  let r : Field A J →ₗ[ℝ] (F → J → ℝ) :=
    { toFun := fun v a => v a.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : r u ∈ V.map r := by
    by_contra hh
    obtain ⟨φ,hφ,hk⟩ := Submodule.exists_le_ker_of_notMem hh
    obtain ⟨b,hb⟩ := restrict_eval (A:=A) Subtype.val φ
    have ha : b ∈ ann V hv := by
      intro x hx
      rw [hb]
      exact hk (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
    exact hφ ((hb u).symm.trans (h _ ha))
  obtain ⟨v,hv',he'⟩ := Submodule.mem_map.mp he
  exact ⟨v,hv',fun a ha => congrFun he' ⟨a,ha⟩⟩



theorem polynomial_representative (V : Submodule ℝ (Field A J))
    (hv : Invariant (V : Set (Field A J))) (hd : Determined V)
    (v : Field A J) (h : ∀ a, ((fun r => v (r+a)) - v) ∈ V) :
    ∃ u : Field A J, u-v ∈ V ∧ ∀ (r : A.Row) (j : J),
      Centered (fun t => u (A.move t r) j - u r j) := by
  let B := ann (A:=A) (J:=J) (V : Set (Field A J)) hv
  obtain ⟨m,ψ,hm,he,hp⟩ := jet B (eval v) (inv_eval hv v h)
  let u := fun a j => ψ (atom a j)
  refine ⟨u,in_space V hv hd (u-v) ?_,?_⟩
  · intro b hb
    have hu : eval u = ψ := readout ψ
    rw [ev_diff,hu,LinearMap.sub_apply,he b hb,sub_self]
  cases m with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | succ m =>
    have hh (b : M A J) : Kills ψ (m+1) b := fun _ hx =>
      hp _ (Submodule.smul_mem_smul hx (Submodule.mem_top (x:=b)))
    intro r j
    have ht := along hh (matrix_track A r) (atom r j)
    have hc (t : ℤ) : r+(A.move t r-r) = A.move t r := by abel
    simpa only [push,hc,u] using ht


end Jets

end Katznelson.Expressions
end
