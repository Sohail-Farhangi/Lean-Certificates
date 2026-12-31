module

public import PMix.FigureLayout

/-! # A layout of the given widths and heights -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.Wedge PMix.Window Set
open Filter
open scoped Matrix Topology

variable {n : ℕ} {w r : Fin (n+1) → ℝ}

namespace Layout
variable (L : Layout w r)

def stock : Set ℝ :=
  range w ∪ range r ∪ range L.a ∪ range (left w) ∪ range (right w) ∪ {L.ε}

def field : Subfield ℝ := Subfield.closure L.stock

instance field_small : Countable L.field :=
  manageable ((((((countable_range w).union (countable_range r)).union (countable_range L.a)).union
    (countable_range (left w))).union (countable_range (right w))).union (countable_singleton _))

def radius : L.field := ⟨L.ε,Subfield.subset_closure (Or.inr rfl)⟩

theorem radius_val : (L.radius:ℝ) = L.ε := rfl

theorem kw (i : Fin (n+1)) : w i ∈ L.field :=
  Subfield.subset_closure (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i,rfl⟩)))))

theorem kr (i : Fin (n+1)) : r i ∈ L.field :=
  Subfield.subset_closure (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i,rfl⟩)))))

theorem ka (i : ℕ) : L.a i ∈ L.field :=
  Subfield.subset_closure (Or.inl (Or.inl (Or.inl (Or.inr ⟨i,rfl⟩))))

theorem kl (i : Fin (n+1)) : left w i ∈ L.field :=
  Subfield.subset_closure (Or.inl (Or.inl (Or.inr ⟨i,rfl⟩)))

theorem kb (i : Fin (n+1)) : right w i ∈ L.field :=
  Subfield.subset_closure (Or.inl (Or.inr ⟨i,rfl⟩))

end Layout
end PMix.Reversal.Figure
