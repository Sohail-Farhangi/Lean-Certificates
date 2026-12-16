module
public import Katznelson.ShearTorus

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

abbrev TopUnit := (⊤ : Subgroup Unit)

theorem prescribe {α : ℝ} (ha : Irrational α) (x : Joint TopUnit) (a : Stream) (k : ℕ) :
    ∃ y ∈ closure (range (fun n : ℕ => (joint (1:Unit) (↑α))^[n] x)),
      Match k a y.2 := by
  induction k with
  | zero =>
    refine ⟨x,subset_closure ⟨0,rfl⟩,fun _ hi => ?_⟩
    omega
  | succ k ih =>
    obtain ⟨u,hu,hm⟩ := ih
    let T := joint (Γ := TopUnit) (1:Unit) (↑α)
    let B := closure (range (fun n : ℕ => T^[n] x))
    have hrun (n : ℕ) : T^[n] u ∈ B := by
      apply MapsTo.closure (s := range (fun j : ℕ => T^[j] x))
        (t := range (fun j : ℕ => T^[j] x)) ?_ ((joint_cont _ _).iterate n) hu
      rintro _ ⟨m,rfl⟩
      exact ⟨n+m,iterate_add_apply _ _ _ _⟩
    obtain ⟨y,hy,_,hc,he⟩ := fill (total_irrational ha) (1:Unit) u (by simp [TopUnit])
      (show (⊤ : Subgroup Unit).lowerCentralSeries k = ⊥ from Subsingleton.elim _ _) (a k)
    refine ⟨y,closure_minimal ?_ isClosed_closure hy,?_⟩
    · rintro _ ⟨n,rfl⟩
      exact hrun (n+1)
    intro i hi
    obtain hi | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
    · exact (hc i hi).trans (hm i hi)
    exact he

theorem every_orbit (k : ℕ) {α : ℝ} (ha : Irrational α) (x : Torus k) :
    Dense (range (fun n : ℕ => (skewShift k α)^[n] x)) := by
  obtain ⟨a,rfl⟩ := lift_torus x
  intro y
  obtain ⟨b,rfl⟩ := lift_torus y
  let v : Joint TopUnit := (↑(1:Unit),a)
  let f := fun z : Joint TopUnit => take k z.2
  have hf : Continuous f := continuous_pi fun j => (continuous_apply _).comp continuous_snd
  obtain ⟨u,hu,hm⟩ := prescribe ha v b k
  have he : f u = take k b := funext fun i => hm i i.isLt
  rw [← he]
  refine MapsTo.closure ?_ hf hu
  rintro _ ⟨n,rfl⟩
  refine ⟨n,?_⟩
  simp only [f,run_stream,v,skew_many]

end Katznelson.Steps.Skew
end
