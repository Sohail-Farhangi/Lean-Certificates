module

public import NilBohr.MalcevPowers
public import NilBohr.ComponentsContraction
public import NilBohr.ComponentsRootDefs

/-! # Global uniqueness of square roots on the simply connected cover

The path group has no involutions by local injectivity and connectedness
of the interval. The loop subgroup is connected, hence every loop has a
square root among loops. A path whose square is a loop must itself be a loop.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Malcev

open NilSystems.Components NilSystems.Components.PathCover Function Subgroup Set Topology
open scoped unitInterval

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem paths_nil [Group.IsNilpotent G] : Group.IsNilpotent (paths G) := by
  let : Group.IsNilpotent (I → G) :=
    Group.isNilpotent_pi_of_bounded_class (Gs := fun _ : I => G)
      (Group.nilpotencyClass G) (fun _ => le_rfl)
  let p : paths G →* (I → G) := ⟨⟨fun f => f.val,rfl⟩,fun _ _ => rfl⟩
  have hp : Injective p := fun _ _ h => Subtype.ext (ContinuousMap.ext (congrFun h))
  exact Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective hp).symm

theorem loops_connected (h : LoopsContract G) :
    PathConnectedSpace (endpoint G).ker := by
  have hj (x : (endpoint G).ker) : Joined x 1 := by
    obtain ⟨F,hf,h1,h0,h2⟩ := h x.val.val x.val.property x.property
    let f : I → (endpoint G).ker := fun t => ⟨⟨F.curry t,h0 t⟩,h2 t⟩
    have hc : Continuous f := (F.curry.continuous.subtype_mk _).subtype_mk _
    exact ⟨⟨⟨f,hc⟩,Subtype.ext (Subtype.ext (ContinuousMap.ext hf)),
      Subtype.ext (Subtype.ext (ContinuousMap.ext h1))⟩⟩
  exact ⟨inferInstance,fun x y => (hj x).trans (hj y).symm⟩

theorem loops_surj [Group.IsNilpotent G] (h : LoopsContract G) (R : LocalRoots G) :
    Surjective (fun x : (endpoint G).ker => x ^ (2 : ℕ)) := by
  let : Group.IsNilpotent (paths G) := paths_nil
  let : PathConnectedSpace (endpoint G).ker := loops_connected h
  have h1 : R.s 1 = 1 := R.inj (R.maps R.h1) R.h1
    ((R.sq _ R.h1).trans (one_mul _).symm)
  apply power_surjective_local
  have ho : IsOpen {x : (endpoint G).ker | MapsTo x.val.val univ R.U} :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ R.ho).preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  apply Filter.mem_of_superset (ho.mem_nhds (show MapsTo (1 : (endpoint G).ker).val.val
    univ R.U from fun _ _ => R.h1))
  intro x hx
  let f : C(I,G) := ⟨R.s ∘ x.val.val,R.cont.comp_continuous x.val.val.continuous
    (fun t => hx (mem_univ t))⟩
  have hz : f 0 = 1 := by
    change R.s (x.val.val 0) = 1
    rw [show x.val.val 0 = 1 from x.val.property,h1]
  have he : f 1 = 1 := by
    change R.s (x.val.val 1) = 1
    rw [show x.val.val 1 = 1 from x.property,h1]
  refine ⟨⟨⟨f,hz⟩,he⟩,?_⟩
  simp only [pow_two]
  exact Subtype.ext (Subtype.ext (ContinuousMap.ext fun t => R.sq _ (hx (mem_univ t))))

theorem paths_inj [Group.IsNilpotent G] [T2Space G] (R : LocalRoots G) :
    Injective (fun x : paths G => x*x) := by
  let : Group.IsNilpotent (paths G) := paths_nil
  apply square_inj
  intro x hx
  have he (t : I) : x.val t * x.val t = 1 := congrArg (fun y : paths G => y.val t) hx
  have hc : IsClopen {t : I | x.val t = 1} := by
    refine ⟨isClosed_eq x.val.continuous continuous_const,?_⟩
    have heq : {t : I | x.val t = 1} = x.val ⁻¹' R.U := by
      ext t
      change x.val t = 1 ↔ x.val t ∈ R.U
      exact ⟨fun h => h.symm ▸ R.h1,fun h => R.inj h R.h1 ((he t).trans (one_mul _).symm)⟩
    rw [heq]
    exact R.ho.preimage x.val.continuous
  have hu := hc.eq_univ ⟨0,x.property⟩
  exact Subtype.ext (ContinuousMap.ext fun t =>
    (show t ∈ {t : I | x.val t = 1} by rw [hu]; exact mem_univ _))

theorem global_inj [Group.IsNilpotent G] [PathConnectedSpace G] [T2Space G]
    (h : LoopsContract G) (R : LocalRoots G) : Injective (fun x : G => x*x) := by
  apply square_inj
  intro x hx
  obtain ⟨a,rfl⟩ := endpoint_onto G x
  have ha : a*a ∈ (endpoint G).ker := by rw [MonoidHom.mem_ker,map_mul,hx]
  obtain ⟨b,hb⟩ := loops_surj h R ⟨a*a,ha⟩
  simp only [pow_two] at hb
  have he : b.val = a := paths_inj R (congrArg Subtype.val hb)
  rw [← he]
  exact b.property

end NilBohr.Malcev
