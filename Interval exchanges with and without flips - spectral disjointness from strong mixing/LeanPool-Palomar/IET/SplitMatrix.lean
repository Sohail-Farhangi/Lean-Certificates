module

public import IET.SplitObjectMove
public import IET.SplitObjectRegular
public import IET.SplitSelection

/-! # Measurable equivariant selection on matrix affine spaces -/

@[expose] public section
noncomputable section
namespace IET.Split.Frames

open Matrix IET.Extraction
variable {X ι κ K E : Type*} [Field K] [Field E] [Algebra K E] [MeasurableSpace X]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [CharZero K] [CharZero E]
  {J : Regular X K} {W : X → Submodule K (Matrix ι κ K)} {p : X → Matrix ι κ K}

def Equivariant (W : X → Submodule K (Matrix ι κ K)) (p w : X → Matrix ι κ K) : Prop :=
  ∀ (x : X) (v : Matrix ι κ K), v - p x ∈ W x → Generic.Infinitesimal (W x) (p x) v →
    w x - p x ∈ W x ∧ ∀ (y : X) (σ : K ≃+* K) (U : Matrix ι ι K) (V : Matrix κ κ K),
      IsUnit U.det → IsUnit V.det →
      (∀ z, z - p x ∈ W x ↔ U * z.map σ * V⁻¹ - p y ∈ W y) →
        U * (w x).map σ * V⁻¹ = w y

theorem Generic.select (G : Generic ι κ K E)
    (hj : J.Glues) (hw : J.Good W) (hp : J.Vec p) :
    ∃ w : X → Matrix ι κ K, J.Vec w ∧ Equivariant W p w := by
  obtain ⟨a,hr,ha,ht⟩ := (G.good hj hw hp).select
  refine ⟨fun x => (a x).1,hr.map (LinearMap.fst K _ _),?_⟩
  intro x v hv hv'
  have hx := G.valid (W x) (p x) v hv hv'
  have hmem := ((G.mem_affine _ _ _).mp (ha x hx).1).1
  have h1 : (a x).2 = 1 := (ha x hx).2
  rw [h1,one_smul] at hmem
  refine ⟨hmem,?_⟩
  intro y σ U V hU hV he
  obtain ⟨τ,hτ⟩ := G.right_exists σ U V hU hV
  have hm := hτ.moves (W := W x) (V := W y) (p := p x) (q := p y) he
  apply G.injective
  exact (hτ.twist (a x).1).symm.trans (Matrix.ext fun i j => ht x y hx σ τ hm (i,j))

theorem matrix_selection (hj : J.Glues) (hw : J.Good W) (hp : J.Vec p) :
    ∃ w : X → Matrix ι κ K, J.Vec w ∧ Equivariant W p w := by
  let : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨G⟩ := generic_available (ι := ι) (κ := κ) (K := K) (E := FractionRing (Poly ι κ K))
  exact G.select hj hw hp

end IET.Split.Frames
end
