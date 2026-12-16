module
public import Katznelson.PowerTest
public import Katznelson.Dictionary

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

def curve (α : ℝ) (n : ℕ) : UnitAddCircle × UnitAddCircle :=
  (↑(2*n*α),↑((n:ℝ)^2*α))

theorem curve_limit {α : ℝ} (ha : Irrational α) (θ : UnitAddCircle) :
    (0,θ) ∈ closure (range (curve α)) := by
  let Γ : Subgroup Unit := ⊤
  let : T2Space (Unit ⧸ Γ) := inferInstance
  let x : Joint Γ := (↑(1:Unit),jet 1 α 0)
  have ht : Total (speed 1 α) :=
    total_irrational (ha.natCast_mul (Nat.factorial_pos _).ne')
  obtain ⟨y,hy,_,hm,he⟩ := fill ht (1:Unit) x (by simp [Γ])
    (by simp [Subgroup.lowerCentralSeries_succ] :
      (⊤ : Subgroup Unit).lowerCentralSeries 1 = ⊥) θ
  let f := fun z : Joint Γ => (z.2 0 - x.2 0,z.2 1)
  have hf : Continuous f := by unfold f; fun_prop
  have hh : f y ∈ closure (range (curve α)) := by
    refine MapsTo.closure ?_ hf hy
    rintro _ ⟨n,rfl⟩
    refine ⟨n+1,?_⟩
    simp only [f,run_stream,first,add_sub_cancel_left,x,powers 1 α _ 1 le_rfl,jet_top]
    refine Prod.ext ?_ rfl
    change (↑(2*((n+1:ℕ):ℝ)*α) : UnitAddCircle) =
      (n+1) • (↑(((1+1:ℕ).factorial:ℝ)*α) : UnitAddCircle)
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
    norm_num [Nat.factorial]
    ring_nf
  simpa only [f,hm 0 one_pos,sub_self,he] using hh

theorem color_limit {q : ℕ} (c : ℤ → Fin q) {α : ℝ} (ha : Irrational α)
    (θ : UnitAddCircle) :
    ∃ i, (0,θ) ∈ closure (curve α '' {n : ℕ | c n = i}) := by
  let F (i : Fin q) := curve α '' {n : ℕ | c n = i}
  have hs : range (curve α) ⊆ ⋃ i, F i := by
    rintro _ ⟨n,rfl⟩
    exact mem_iUnion.mpr ⟨c n,n,rfl,rfl⟩
  have h := closure_mono hs (curve_limit ha θ)
  rw [closure_iUnion_of_finite] at h
  exact mem_iUnion.mp h

end Katznelson.Steps
end
