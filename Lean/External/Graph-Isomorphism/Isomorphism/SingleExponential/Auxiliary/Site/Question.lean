module

public import Isomorphism.SingleExponential.Auxiliary.Site.Selected
public import Isomorphism.SingleExponential.Auxiliary.Site.Labels

@[expose] public section

/-!
# A projected question in the original coordinates

The retained coefficient may be either original algebra. The
opposite side is now an actual subalgebra of row endomorphisms.
Both cases use the same child construction and reply conversion.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open Adaptive TreeWire

structure Question (w : Site) where
  k : ℕ
  display : Forest.Display w.x (Fin k)
  mask : Finset (Fin k)
  A : Type
  [ring : Ring A]
  [algebra : Algebra w.F A]
  [action : Module Aᵐᵒᵖ w.j.V]
  [tower : IsScalarTower w.F Aᵐᵒᵖ w.j.V]
  m : ℕ
  a : Basis (Fin m) w.F A
  E : Subalgebra w.F w.M
  c : IndexedBasis w.F E
  P : Pair w.F (display.parts.block mask) w.j.V A E
  acts : ∀ g x, P.D.action.act g x = w.localPair.D.action.act g.val x
  target : w.j.V
  positive : 0 < w.j.degree
  balanced : display.parts.Balanced mask
  retained : m ≤ w.j.m ∨ m ≤ w.j.l
  bounded : c.1 ≤ w.j.n*w.j.n
  proper : P.solutions w.source target ≠ Set.univ
  covers : display.parts.mask mask '' w.localPair.solutions w.source w.target ⊆
    P.solutions w.source target

namespace Question

attribute [instance] ring algebra action tower

variable {w : Site} (q : w.Question)

abbrev job := w.child q.display q.mask q.a q.c q.P q.target

abbrev probe := w.probe q.display q.mask q.a q.c q.P q.target
  q.positive q.balanced q.retained q.bounded q.proper q.covers

theorem lifted (g : q.display.parts.block q.mask) :
    q.job.lift g = operation w.j.b ((w.operator g.val).val.unop) := by
  refine (Base.matrix w.j.b (q.P.D.action.act g)).trans ?_
  exact congrArg (operation w.j.b) (funext (q.acts g))

end Question

namespace Route

variable {w : Site} (z : w.Route)

abbrev leftQuestion (t : z.Left) : w.Question where
  k := z.k
  display := z.display
  mask := z.mask
  A := w.j.A
  m := w.j.m
  a := w.j.firstBasis
  E := t.coeff
  c := t.basis
  P := z.cut.onLeft t
  acts := fun _ _ => rfl
  target := t.target
  positive := z.positive
  balanced := z.choice.balanced
  retained := Or.inl le_rfl
  bounded := t.bound
  proper := z.cut.left_proper t
  covers := z.cut.left_covers t

abbrev rightQuestion (t : z.Right) : w.Question where
  k := z.k
  display := z.display
  mask := z.maskᶜ
  A := w.j.B
  m := w.j.l
  a := w.j.secondBasis
  E := t.coeff
  c := t.basis
  P := z.cut.onRight t
  acts := fun _ _ => rfl
  target := t.target
  positive := z.positive
  balanced := z.display.parts.balanced_compl z.choice.balanced
  retained := Or.inr le_rfl
  bounded := t.bound
  proper := z.cut.right_proper t
  covers := z.cut.right_covers t

end Route

namespace Question

structure Visible {α : Type} (Γ : Formula.Context α) (w : α → Site)
    (q : ∀ i, (w i).Question) : Prop where
  input : Site.Visible Γ w
  chosen : Shown Γ (fun i => (q i).display) (fun i => (q i).mask)
  rest : Shown Γ (fun i => (q i).display) (fun i => (q i).maskᶜ)
  table : Word Γ (fun i => GI.RAM.Quartic.Affine.Radical.table (expanded (q i).a))
  data : Word Γ (fun i => series (column (q i).a (w i).j.b))
  coeff : Correction Γ (fun i => (w i).j.b) (fun i => (q i).c.2)
  target : Word Γ (fun i => vector (w i).j.b (q i).target)

end Question

end GI.RAM.Auxiliary.SingleExponential.Double.Site
