module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Fourth
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.OrderedSlots

@[expose] public section

/-!
# Slot coordinates in the joined fourth power

The moving slots have ordinary fourth-power bases. Every nonmoving
slot has just the coordinate of its chosen line. The caller gives
a list of positions and the original moving coordinates.
-/

noncomputable section

namespace GI.Vector.Coordinates.Join.Quartic

open GI.FiniteAlgebra Module GI.Vector.Affine.Frame Decompose.Effective
open scoped TensorProduct

variable {F G U X J : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {ρ : LinearRight F G U} {π : G →* Equiv.Perm X}
    (S : Decompose.System ρ (extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))
    [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [Module.Finite F U] [Nontrivial U] [∀ i, Module.Finite F (V i)]

def productWidth (n : X → ℕ) : X ⊕ J → ℕ
  | .inl i => (n i * n i) * (n i * n i)
  | .inr _ => 1

def fourIndex (n : ℕ) : Four (Fin n) ≃ Fin ((n*n)*(n*n)) :=
  (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

variable {n : X → ℕ} (b : ∀ i, Basis (Fin (n i)) F (V (.inl i)))

def slotBasis (a : (scheme S L).family.I) :
    ∀ i, Basis (Fin (productWidth (J := J) n i)) F ((scheme S L).Slot a i)
  | .inl i => (fourBasis (b i)).reindex (fourIndex _)
  | .inr _ => Basis.singleton (Fin 1) F

variable [∀ i, NeZero (n i)] (xs : List (X ⊕ J)) (hs : Listing xs)

def orderedSlots : (scheme S L).OrderedSlots where
  slots := xs
  listing := hs
  width _ := productWidth n
  positive _ i := by
    change X ⊕ J at i
    cases i <;> simp only [productWidth] <;> infer_instance
  basis := slotBasis S L b

theorem moving_basis (a : (scheme S L).family.I) (i : X) (t : Four (Fin (n i))) :
    (orderedSlots S L b xs hs).basis a (.inl i) (fourIndex _ t) =
      fourBasis (b i) t := by
  exact (Basis.reindex_apply (fourBasis (b i)) (fourIndex _) (fourIndex _ t)).trans
    (congrArg (fourBasis (b i)) ((fourIndex _).symm_apply_apply t))

theorem line_basis (a : (scheme S L).family.I) (j : J) :
    (orderedSlots S L b xs hs).basis a (.inr j) (0 : Fin 1) = (1 : F) :=
  Basis.singleton_apply (Fin 1) F 0

end GI.Vector.Coordinates.Join.Quartic
