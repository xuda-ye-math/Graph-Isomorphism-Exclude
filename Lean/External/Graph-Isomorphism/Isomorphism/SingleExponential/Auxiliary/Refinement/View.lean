module

public import Isomorphism.SingleExponential.Auxiliary.Components.Side
public import Isomorphism.SingleExponential.Auxiliary.Components.View
public import GIReduce.Auxiliary.SingleExponential.Refinement.Ground

@[expose] public section

/-!
# What remains visible as the coefficient systems shrink

The static data stay in the outer context. The variable part can
be recovered entirely from a bounded word of matrices and vectors.
The list of faithful labels never changes.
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

structure Static (Γ : Formula.Context α)
    (B : ∀ i, Ground (ZMod (p i)) (O i) (W i)) : Prop where
  algebra : Nonunit.Visible Γ (fun i => (B i).ambient.2)
  residue : Nonunit.Visible Γ (fun i => (B i).residue.2)
  space : Map Γ (fun i => (B i).space.2) (fun i => (B i).ambient.2)
    (fun i => (B i).V.subtype)
  read : Map Γ (fun i => (B i).ambient.2) (fun i => (B i).residue.2)
    (fun i => (B i).read)
  source : Word Γ (fun i => vector (B i).ambient.2 (B i).x.val)

variable {G : α → Type} [∀ i, Group (G i)] [∀ i, Finite (O i)]
    {T : ∀ i, Set (G i)} {Z : ∀ i, Set (W i)ˣ}
    {B : ∀ i, Ground (ZMod (p i)) (O i) (W i)} {l : ∀ i, List (G i)}
    {s : ∀ i, GI.Auxiliary.SingleExponential.Refinement.State (B i) (T i) (Z i)}

structure Current (Γ : Formula.Context α) (l : ∀ i, List (G i))
    (s : ∀ i, GI.Auxiliary.SingleExponential.Refinement.State (B i) (T i) (Z i)) : Prop where
  first : Map Γ (fun i => (s i).a.2) (fun i => (B i).ambient.2)
    (fun i => (s i).P.coeff.val.toLinearMap)
  second : Map Γ (fun i => (s i).b.2) (fun i => (B i).ambient.2)
    (fun i => (s i).R.coeff.val.toLinearMap)
  target : Word Γ (fun i => vector (B i).ambient.2 (s i).y.val)
  pLifts : Word Γ (fun i => matrix (B i).ambient.2 ((l i).map fun a =>
    ((s i).P.lift a).val))
  rLifts : Word Γ (fun i => matrix (B i).ambient.2 ((l i).map fun a =>
    ((s i).R.lift a).val))
  right : Word Γ (fun i => vector (B i).residue.2 (s i).link.right.factor.val)
  left : Word Γ (fun i => vector (B i).residue.2 (s i).link.left.factor.val)

omit [∀ i, Finite (O i)] in
theorem Static.weaken (h : Static Γ B) {e : β → α} (f : Inclusion Γ Δ e) :
    Static Δ (fun i => B (e i)) :=
  ⟨h.algebra.weaken f,h.residue.weaken f,h.space.weaken f,h.read.weaken f,h.source.weaken f⟩

theorem Current.weaken (h : Current Γ l s) {e : β → α} (f : Inclusion Γ Δ e) :
    Current Δ (fun i => l (e i)) (fun i => s (e i)) :=
  ⟨h.first.weaken f,h.second.weaken f,h.target.weaken f,h.pLifts.weaken f,h.rLifts.weaken f,
    h.right.weaken f,h.left.weaken f⟩

omit [∀ i, Finite (O i)] in
theorem Static.reindex (h : Static Γ B) (e : β → α) :
    Static (Γ.reindex e) (fun i => B (e i)) := h.weaken ⟨id,fun _ _ => rfl⟩

theorem Current.reindex (h : Current Γ l s) (e : β → α) :
    Current (Γ.reindex e) (fun i => l (e i)) (fun i => s (e i)) := h.weaken ⟨id,fun _ _ => rfl⟩

end GI.RAM.Auxiliary.SingleExponential.RefinementRAM
