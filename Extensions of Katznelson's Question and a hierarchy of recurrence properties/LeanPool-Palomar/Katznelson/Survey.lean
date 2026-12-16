module
public import Katznelson.Moves
public import Katznelson.Avoid

/-! Fix all possible experiments before sampling the table.
A listing need not actually be produced by any bad walk. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset Classical

abbrev Displacements (n U : ℕ) := Fin n → Fin (2*U+1)
def decode {n U : ℕ} (d : Displacements n U) (i : Fin n) : ℤ :=
  (d i).val - (U:ℤ)

theorem decode_bound {n U : ℕ} (d : Displacements n U) (i : Fin n) : |decode d i| ≤ U := by
  unfold decode
  rw [abs_le]
  have := (d i).isLt
  omega

theorem encode {n U : ℕ} (d : Fin n → ℤ) (h : ∀ i, |d i| ≤ U) :
    ∃ e : Displacements n U, decode e = d := by
  simp only [abs_le] at h
  refine ⟨fun i => ⟨(d i + (U:ℤ)).toNat,by specialize h i; omega⟩,?_⟩
  funext i
  unfold decode
  dsimp
  specialize h i
  omega

variable {n M s N J U P : ℕ} (H : Rows n M s)

abbrev Listing (N J U : ℕ) :=
  H.V × (Fin N → H.Letter) × (Fin J → Fin N × Fin n × Displacements n U)

def seen (b : H.Listing N J U) (t : Fin J) := H.location b.1 b.2.1 (b.2.2 t).1.val

def scan (P : ℕ) (b : H.Listing N J U) (u : Fin J × Fin P) (l : Fin M) :=
  (H.key (b.2.2 u.1).2.1 (H.seen b u.1) (decode (b.2.2 u.1).2.2) l,u.2)

def amplitude (P : ℕ) (b : H.Listing N J U) (u : Fin J × Fin P) :=
  H.c (b.2.2 u.1).2.1 (H.seen b u.1)

def Readable (P : ℕ) (b : H.Listing N J U) :=
  Fresh (H.scan P b) (H.free b.2.1)

def Failed (R : ℕ) (b : H.Listing N J U) (z : H.Seed P) :=
  ∀ t : Fin J, ∀ q : Fin P,
    ‖H.vec z (b.2.2 t).2.1 (H.seen b t) (decode (b.2.2 t).2.2) q‖ ≤ R

def Clean (N J U R : ℕ) (z : H.Seed P) :=
  ∀ b : H.Listing N J U, H.Readable P b → ¬ H.Failed R b z

theorem clean_exists {R K : ℕ}
    (hm : 2*N ≤ M) (hn : (4*R+1)^2*K ≤ N/2+1)
    (hcard : Fintype.card (H.Listing N J U) ^ 2 < K^(J*P)) :
    ∃ z : H.Seed P, H.Clean N J U R z := by
  let A (b : H.Listing N J U) := (univ : Finset (H.Seed P)).filter
    fun z => H.Readable P b ∧ H.Failed R b z
  have he (b : H.Listing N J U) :
      (A b).card ^ 2 * K^(J*P) ≤ (Fintype.card (H.Seed P))^2 := by
    by_cases hb : H.Readable P b
    case neg => simp [A,hb]
    have hd : (4*R+1)^2*K ≤ (H.free b.2.1).card/2 + 1 := by
      have hu := H.free_card b.2.1
      omega
    have hw := probe_saving _ (H.amplitude P b) _ hd hb (fun _ _ => H.unit _ _ _)
      (A b) (fun _ ht u => (mem_filter.mp ht).2.2 u.1 u.2)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hw
    convert hw using 2
    exact congrArg (fun v : Fintype (H.Seed P) => @Fintype.card (H.Seed P) v)
      (Subsingleton.elim _ _)
  obtain ⟨z,hz⟩ := avoid_all A hcard he
  exact ⟨z,fun b hb ht => hz b (mem_filter.mpr ⟨mem_univ _,hb,ht⟩)⟩

end Katznelson.FiniteRotation.Rows
end
