module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Builder
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Columns

@[expose] public section

/-!
# Numbered tensor bases and stabilizer lists

Use tensor products of the local quotient bases. For the numbered
basis the explicit finite-array formula computes each matrix entry.
The original stabilizer generators are obtained by Schreier traversal
of the numbered labels.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decomposition.Scheme

open Module GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    {D : Decomposition (N.actionOver F)} (S : D.Scheme)
    (hk : Fintype.card S.family.I ≤ N.dimension^132)
    (i : Fin (Fintype.card S.family.I))

def labelGens : List (S.stabilizerOver hk i) :=
  asMembers _ (Sift.stabilizerList (S.family.chartOver hk).labels i N.gens)
    (by
      have h := Sift.stabilizerList_correct (S.family.chartOver hk).labels i N.gens
      rw [N.generated,top_inf_eq] at h
      exact h)

theorem labelGens_top : listGroup (S.labelGens hk i) = ⊤ :=
  asMembers_generated _ _ _

theorem labelGens_length :
    (S.labelGens hk i).length ≤ N.dimension^132 * (2 * N.gens.length) := by
  rw [labelGens,asMembers,List.length_map,List.length_attach]
  have h := Sift.stabilizerList_length (S.family.chartOver hk).labels i N.gens
  rw [Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ hk)

abbrev LocalIndex (x : D.X) := Fin (finrank F (S.numberedSlot i x))
abbrev MultiIndex := ∀ x, S.LocalIndex i x
abbrev rankAt := Fintype.card (S.MultiIndex i)

def basisAt (x : D.X) : Basis (S.LocalIndex i x) F (S.numberedSlot i x) :=
  finBasis F _

def tensorBasis : Basis (Fin (S.rankAt i)) F (S.family.W (S.family.numbering i)) :=
  (Basis.piTensorProduct (S.basisAt i)).reindex (Fintype.equivFin _)

theorem rankAt_bound (hs : N.action.Simple) (hn : 0 < N.dimension) :
    S.rankAt i ≤ N.dimension ^ 4 := by
  have h := S.family.dim_over i hs hn
  rw [finrank_eq_card_basis (S.tensorBasis i),Fintype.card_fin] at h
  exact h

theorem entryAt {H : Type} [Group H] (M : TensorMotion F (S.numberedSlot i) H)
    (g : H) (r s : Fin (S.rankAt i)) :
    (S.tensorBasis i).repr (M.operator g (S.tensorBasis i s)) r =
      TensorMotion.numberedEntry (M.π g) (M.localMatrix (S.basisAt i) g)
        (Fintype.equivFin (S.MultiIndex i)) r s :=
  M.numberedEntry_eq (S.basisAt i) g _ _ _

end GI.Vector.Coordinates.Decomposition.Scheme
