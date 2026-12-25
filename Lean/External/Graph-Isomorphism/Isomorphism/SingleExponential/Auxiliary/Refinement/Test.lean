module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Projection
public import Isomorphism.SingleExponential.Auxiliary.Basis.Translate

@[expose] public section

/-!
# Displaying the two possible cuts

Whether the offending algebra is on the left or on the right,
the ideal rows and their translates are in the same residue basis.
Only their respective accumulated factors differ.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.RefinementRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Refinement BasisRAM

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {O W : α → Type} [∀ i, Ring (O i)] [∀ i, Algebra (ZMod (p i)) (O i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]

open GI.Auxiliary.Radical
open scoped Classical

structure Rows (Γ : Formula.Context α) (b : ∀ i, IndexedBasis (ZMod (p i)) (W i))
    {Z : ∀ i, Set (W i)ˣ} (c : ∀ i, Cut (ZMod (p i)) (Z i)) : Prop where
  first : Word Γ (fun i => matrix (b i).2 (c i).rows)
  second : Word Γ (fun i => matrix (b i).2 (c i).target)

variable {G : α → Type} [∀ i, Group (G i)] [∀ i, Finite (O i)]
    {T : ∀ i, Set (G i)} {Z : ∀ i, Set (W i)ˣ}
    {B : ∀ i, Ground (ZMod (p i)) (O i) (W i)} {l : ∀ i, List (G i)}
    {s : ∀ i, GI.Auxiliary.SingleExponential.Refinement.State (B i) (T i) (Z i)}

namespace Current

variable (v : Static Γ B) (h : Current Γ l s)
include h v

theorem rightProjection :
    Projection Γ (fun i => (B i).residue) (fun i => (s i).link.right) (fun i => (s i).a) :=
  Projection.of_map (b := fun i => (B i).ambient) v.residue v.read (fun i => (s i).right)
    h.first h.right

theorem leftProjection :
    Projection Γ (fun i => (B i).residue) (fun i => (s i).link.left) (fun i => (s i).b) :=
  Projection.of_map (b := fun i => (B i).ambient) v.residue v.read (fun i => (s i).left)
    h.second h.left

variable [∀ i, Finite (W i)] [∀ i, IsSemisimpleRing (W i)]

theorem rightRows (o : ∀ i, (s i).link.right.Rows (B i).residue)
    (e : ∀ i, (s i).link.right.test (s i).a (B i).residue
      (Double.Base.prime (p i)) = .bad (o i)) :
    Rows Γ (fun i => (B i).residue) (fun i => (s i).rightCut (o i)) := by
  have u := (h.rightProjection v).rows o e
  exact ⟨u,movedRows v.residue _ _ u h.right⟩

theorem leftRows (o : ∀ i, (s i).link.left.Rows (B i).residue)
    (e : ∀ i, (s i).link.left.test (s i).b (B i).residue
      (Double.Base.prime (p i)) = .bad (o i)) :
    Rows Γ (fun i => (B i).residue) (fun i => (s i).leftCut (o i)) := by
  have u := (h.leftProjection v).rows o e
  exact ⟨u,movedRows v.residue _ _ u h.left⟩

end Current

end GI.RAM.Auxiliary.SingleExponential.RefinementRAM
