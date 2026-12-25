module

public import GIMachine.Auxiliary.SingleExponential.Operators.Paths.NonuniformSide
public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformSquare

@[expose] public section

/-!
# Displaying the initial one-sided ideal and its endomorphisms

Extract the ideal as the fixed space of multiplication by the vertex
idempotent. To read one entry of a block, multiply an ideal basis vector
in the ambient ring, then recover its coordinates in the ideal.
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

noncomputable section

attribute [local irreducible] vertexNum pairDeck pairAt

section Multiplication

variable {α : Type} {Γ : Context α} {p n : α → ℕ}
    [∀ i, Fact (p i).Prime] {A : α → Type}
    [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (a : Nonunit.Visible Γ b) (d : α → Hand)
    (hd : Num Γ (fun i => bit (d i = Hand.right)))
    (w : ∀ i, A i) (hw : Word Γ (fun i => vector (b i) (w i)))
include a hd hw

theorem applyWord (x : ∀ i, A i) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Word Γ (fun i => vector (b i) (applyOn (p i) (d i) (w i) (x i))) := by
  apply (Word.iteEq hd (Num.const Γ 1) (a.mul x w hx hw) (a.mul w x hw hx)).congr
  intro i
  simp only [bit_eq, applyOn]
  split <;> rfl

theorem applyMap : BasisRAM.Map Γ b b (fun i => applyOn (p i) (d i) (w i)) := by
  have t : Shown Γ b := ⟨a.prime, a.size⟩
  refine ⟨t,t,t.collect b _ ?_⟩
  exact applyWord (a.liftFin n) (fun z => d z.1) (hd.liftFin n)
    (fun z => w z.1) (hw.liftFin n) (fun z => b z.1 z.2)
    ((t.liftFin n).entry Sigma.snd (Num.finIndex Γ n))

end Multiplication

variable {α β : Type} {Γ : Context α} {Δ : Context β} {r : α → Row}

namespace Seen

variable (h : Seen Γ r)
include h

theorem side : Num Γ (fun i => bit ((r i).v.1 = Hand.right)) :=
  vertexSideOf h.given _ h.first

theorem center : Word Γ (fun i => vector (r i).q.ambient.2 (r i).v.2.val.val) :=
  vertexCenterOf h.given _ h.first

theorem base :
    Subbasis Γ (fun i => (r i).q.ambient.2)
      (fun i => SideSpace (r i).q.P (r i).q.R (r i).v) := by
  have u := applyMap h.given.algebra (fun i => (r i).v.1) h.side
    (fun i => (r i).v.2.val.val) h.center
  have eq := funext (fun i => side_kernel (r i).q.P (r i).q.R (r i).v)
  rw [eq]
  exact kernel (u.sub (BasisRAM.Map.identity u.source))

theorem size : Num Γ (fun i => (r i).base.1) := h.base.source.size

private theorem choose (x y : ∀ i, Fin (r i).base.1) (hx : Num Γ (fun i => (x i).val))
    (hy : Num Γ (fun i => (y i).val)) :
    Num Γ (fun i => (if (r i).v.1 = .right then x i else y i).val) := by
  apply (h.side.iteEq (Num.const _ 1) hx hy).congr
  intro i
  simp only [bit_eq]
  split <;> rfl

theorem entry (T : ∀ i, SideAlg (ZMod (r i).a.p) (r i).q.P (r i).q.R (r i).v)
    (w : ∀ i, (r i).a.W)
    (e : ∀ i, Represents (r i).q.P (r i).q.R (r i).v (T i) (w i))
    (hw : Word Γ (fun i => vector (r i).q.ambient.2 (w i)))
    (j k : ∀ i, Fin (r i).base.1)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Coeff Γ (fun i => sideMatrixEquiv (r i).q.P (r i).q.R (r i).base.2 (T i) (j i) (k i)) := by
  let u := fun i => if (r i).v.1 = .right then j i else k i
  let v := fun i => if (r i).v.1 = .right then k i else j i
  let t := fun i => (r i).base.2 (u i)
  let x := fun i => linear (r i).q.P (r i).q.R (r i).v (T i) (t i)
  have ht := h.base.atBasis u (h.choose j k hj hk)
  have hx := applyWord h.given.algebra (fun i => (r i).v.1) h.side w hw
    (fun i => (t i).val) ht
  have hx' := h.base.back (fun _ => Subtype.val_injective) x
    (hx.congr fun i => congrArg (vector (r i).q.ambient.2) (e i (t i)).symm)
  exact (basis_residue (c := fun i => (r i).base.2) (v := x) hx'
    (r := v) (h.choose k j hk hj)).congr fun i => (side_entry _ _ _ _ _ _ _).symm

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
