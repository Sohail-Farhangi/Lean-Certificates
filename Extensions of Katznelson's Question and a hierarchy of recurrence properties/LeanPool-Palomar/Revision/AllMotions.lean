module
public import Revision.Diagonal

/-! Pointwise returns simultaneously with an arbitrary prescribed motion, not only the generator. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {A : Type} [Group A] [TopologicalSpace A] [SeparatelyContinuousMul A]
  {X : Type} [MetricSpace X] [CompactSpace X] {a : A} (T : System X)
  [hd : Fact (Drive.Distal T)]

theorem arbitrary_motion (ha : Placed a) {g : A}
    (hg : g ∈ closure (Set.range fun m : ℤ => a^m)) : (g,(1:E T)) ∈ links a T := by
  have hb := diag a T ha
  let D := {b : A | (b,(1:E T)) ∈ links a T}
  have hc : IsClosed D :=
    (links_closed a T).preimage (continuous_id.prodMk continuous_const)
  refine closure_minimal (t := D) ?_ hc hg
  rintro _ ⟨m,rfl⟩
  by_contra hn
  let U := (fun b => b * a^(m-1)) ⁻¹' Dᶜ
  have hu : a ∈ U := by
    change a * a^(m-1) ∉ D
    rwa [show a * a^(m-1) = a^m by
      calc
        _ = a^(1:ℤ) * a^(m-1) := by rw [zpow_one]
        _ = _ := by rw [← zpow_add,show 1+(m-1) = m by omega]]
  obtain ⟨n,⟨hl,hm⟩,_⟩ := ha U
    (hc.isOpen_compl.preimage (continuous_mul_const _)) hu (m.natAbs+2)
    1 one_pos 1 one_pos (fun _ => 0)
  apply hm
  change a^n * a^(m-1) ∈ D
  let k := ((n:ℤ)+(m-1)).toNat
  have he : (k:ℤ) = (n:ℤ)+(m-1) := by dsimp [k]; omega
  rw [← zpow_natCast,← zpow_add,← he,zpow_natCast]
  have hx := link_pow a T hb k (by omega)
  rwa [one_pow] at hx

theorem simultaneous [FirstCountableTopology A] (ha : Placed a) {g : A}
    (hg : g ∈ closure (Set.range fun m : ℤ => a^m)) (x : X) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => a^(n i)) atTop (𝓝 g) ∧
      Tendsto (fun i => T (n i) x) atTop (𝓝 x) := by
  have hc : MapClusterPt (g,x) atTop (fun n : ℕ => (a^n,T n x)) := by
    rw [mapClusterPt_atTop_iff_forall_mem_closure]
    intro k
    have hf : Continuous (fun z : A × E T => (z.1,z.2.val x)) :=
      continuous_fst.prodMk ((continuous_apply x).comp ((em T).continuous.comp continuous_snd))
    refine MapsTo.closure ?_ hf (Set.mem_iInter.mp (arbitrary_motion T ha hg) k)
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,hj,rfl⟩
  obtain ⟨n,hn,h⟩ := hc.tendsto_subseq
  exact ⟨n,hn,(continuous_fst.tendsto _).comp h,(continuous_snd.tendsto _).comp h⟩

end Katznelson.Hull
end
