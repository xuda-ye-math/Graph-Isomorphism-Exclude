module

public import GIReduce.LogSquared.Coordinates.ReadInputs
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Matrices

@[expose] public section

/-! # An ordered basis by suffix tests on the images of elementary tensors -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native


open Module GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra

namespace Pivots
variable {E V W : Type} [Field E] [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] {n : ℕ}

def projected (b : Basis (Fin n) E V) (q : Fourth E V →ₗ[E] W) :=
  (products E (products E (List.ofFn b))).map q

theorem projected_spans (b : Basis (Fin n) E V) (q : Fourth E V →ₗ[E] W)
    (hq : Function.Surjective q) : Spans E (projected b q) := by
  have hs : Spans E (List.ofFn b) := by
    have h : {x | x ∈ List.ofFn b} = Set.range b := by ext; simp [List.mem_ofFn]
    rw [Spans,h]
    exact b.span_eq
  exact (products_span (products_span hs)).image q hq

theorem projected_length (b : Basis (Fin n) E V) (q : Fourth E V →ₗ[E] W) :
    (projected b q).length = n^4 := by
  rw [projected,List.length_map,products_length,products_length,List.length_ofFn,← pow_mul]

def chosen (s : List W) (hs : Spans E s) :
    Basis (Fin (ExtensionRows.select E s).length) E W :=
  Basis.mk (ExtensionRows.select_spec s).1 (by
    rw [← rowSpan_range,(ExtensionRows.select_spec s).2]
    exact le_of_eq hs.symm)

def ordered (s : List W) (hs : Spans E s) : Basis (Fin (finrank E W)) E W :=
  (chosen s hs).reindex (finCongr (by rw [finrank_eq_card_basis (chosen s hs),Fintype.card_fin]))

end Pivots

end GI.LogSquared.Coordinates.Native
end
