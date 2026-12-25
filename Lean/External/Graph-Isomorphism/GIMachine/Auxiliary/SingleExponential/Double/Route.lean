module

public import GIMachine.Auxiliary.SingleExponential.Double.Probe
public import GIReduce.Auxiliary.SingleExponential.Projection.Images
public import GIReduce.Auxiliary.SingleExponential.Forest.Output

@[expose] public section

/-!
# Choosing the strict projection or finishing locally

The test for a constant label set uses the two image algebras. On
the other branch use the first active factor and one of its two
nested cuts. Every surviving route records strict descent in the
prime-field dimension.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open GI.Auxiliary

namespace Site

variable (w : Site)

abbrev field := Basis.singleton (Fin 1) (ZMod w.j.p)
abbrev leftBasis := imageBasis w.j.b w.j.firstBasis
abbrev rightBasis := imageBasis w.j.b w.j.secondBasis

def identityTest := Model.test w.j.b w.j.firstBasis w.j.secondBasis w.field w.source w.target

theorem identityTest_iff :
    w.identityTest ↔ 1 ∈ w.localPair.solutions w.source w.target :=
  Model.test_iff w.j.b w.j.firstBasis w.j.secondBasis w.localPair w.field w.source w.target

def trivial (h : Subsingleton w.x.K) : w.x.Restriction :=
  w.fixed (fun g => by rw [h.elim g 1]) w.identityTest w.identityTest_iff

def constant (h : Model.scalars w.localPair.D.action = ⊤) : w.x.Restriction :=
  w.fixed (scalar_test w.localPair h w.source w.target) w.identityTest w.identityTest_iff

structure Route where
  positive : 0 < w.j.degree
  k : ℕ
  display : Forest.Display w.x (Fin k)
  choice : Selection w.localPair w.x.localList w.x.local_top display.parts w.source

def route (normal : Forest.Displayed w.x) : w.x.Restriction ⊕ w.Route :=
  match normal with
  | .trivial h => .inl (w.trivial h)
  | .product hp k d small _ _ _ =>
    match h : Model.active w.localPair d.parts with
    | none => .inl (w.constant (inactive w.localPair d.parts h))
    | some i =>
      let : Finite w.j.charged.G := w.j.charged.D.finite
      .inr ⟨hp,k,d,select w.localPair w.x.localList w.x.local_top d.parts small w.source i
        (nonscalar w.localPair d.parts h)⟩

namespace Route

variable {w} (z : w.Route)

abbrev mask := z.choice.mask

abbrev cut := Model.split w.localPair z.display.parts z.mask w.x.localList w.x.local_top

abbrev answer := z.cut.left.solutions z.cut.right w.source w.target

abbrev Left := z.cut.Left w.source w.target w.j.n
abbrev Right := z.cut.Right w.source w.target w.j.n

def first (t : z.Left) : w.Probe :=
  w.probe z.display z.mask w.j.firstBasis t.basis (z.cut.onLeft t) t.target
    z.positive z.choice.balanced (Or.inl le_rfl) t.bound
    (z.cut.left_proper t) (z.cut.left_covers t)

def second (t : z.Right) : w.Probe :=
  w.probe z.display z.maskᶜ w.j.secondBasis t.basis (z.cut.onRight t) t.target
    z.positive (z.display.parts.balanced_compl z.choice.balanced) (Or.inr le_rfl) t.bound
    (z.cut.right_proper t) (z.cut.right_covers t)

theorem cross : Cross z.cut.left.operators z.cut.right.operators := by
  let : Finite w.j.charged.G := w.j.charged.D.finite
  exact z.cut.cross

abbrev Common :=
  Projection.Common z.cut.left z.cut.right w.source w.target z.cut.L.list z.cut.R.list w.j.n

def project :=
  Projection.project (A := z.cut.left) (B := z.cut.right)
    w.field w.j.b w.leftBasis.2 w.rightBasis.2 z.cut.L.generated z.cut.R.generated z.cross
    w.source w.target

theorem rounds : z.project.2 ≤ 2*w.j.n :=
  Projection.project_bound (A := z.cut.left) (B := z.cut.right)
    w.field w.j.b w.leftBasis.2 w.rightBasis.2 z.cut.L.generated z.cut.R.generated z.cross
    w.source w.target

theorem strict (t : z.Common) : (t.basis w.j.b w.leftBasis.2).1 < w.j.dimension := by
  rw [w.j.dimension_eq]
  exact z.cut.strict_dimension z.choice.strict t w.j.b w.leftBasis.2

end Route
end Site

end GI.RAM.Auxiliary.SingleExponential.Double
