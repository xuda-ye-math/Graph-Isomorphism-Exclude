module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Trial

@[expose] public section

/-!
# One complete lower step

A pair with an empty transporter asks no questions. A nonempty
transporter contributes the ordered sweep of its trial labels.
The final recursive call is made on the matrix of merged answers.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ}

theorem run_after {A B Q : Type} {P : Q → Type} (f : ∀ q, P q) (k : ℕ)
    (p : Query P A) (g : A → Query P B) :
    (Query.charge k (p.bind g)).run f = (g (p.run f)).run f := by
  rw [Query.run,Query.run_bind]

namespace Stage

variable (x : Stage r a) (D : x.z.At x.U)

def align (b e : x.Parent) := transporter x.z.base x.layer.action b e
def pair (b : x.Parent) (u : x.z.H) : x.Cmd :=
  x.z.S.gather (x.trial D b u)
def cell (b e : x.Parent) : x.Cmd := x.layer.align x.z.S (x.pair D) b e
def sweep := x.layer.advance x.z.S (x.pair D)
def parents := (x.sweep D).run x.z.f
def last : x.Cmd := D x.layer.action x.layer.kernel (x.parents D)

theorem parent_small : SmallCells x.z.s (x.parents D) :=
  x.layer.advance_compact x.z.S (x.pair D) x.z.f
    (fun _ _ => x.z.S.gather_compact _ _)

def parent : Board r a where
  z := x.z
  n := x.layer.count
  τ := x.layer.action
  c := x.parents D
  small := x.parent_small D

variable (M : Merge x.Work.x.r x.z.y.d) (hb : x.bot ≤ x.τ.toPerm.ker)

def full : x.Cmd := x.A.stage x.z.S x.z.t x.Work.hd M D x.τ hb x.c
def setup := Fixed.Factor.setup (x.z.t.measure x.z.R) * x.z.t.measure x.z.R ^ x.Work.x.r.operation

theorem visit_eq : x.A.visit x.z.S x.z.t x.Work.hd M D x.τ hb x.c = x.pair D := by
  funext b u
  unfold Fixed.Factor.visit
  rw [dite_eq_left x.abelian]
  rfl

theorem full_eq : x.full D M hb = Query.charge x.setup
    ((x.sweep D).bind (D x.layer.action x.layer.kernel)) := by
  unfold full Fixed.Factor.stage
  rw [x.visit_eq D M hb]
  rfl

theorem full_log : x.Work.log (x.full D M hb) =
    x.Work.log (x.sweep D) ++ x.Work.log (x.last D) := by
  change (x.full D M hb).requests x.z.f = (x.sweep D).requests x.z.f ++ (x.last D).requests x.z.f
  erw [x.full_eq D M hb,Query.requests,Query.requests_bind]
  rfl

theorem full_out : x.Work.out (x.full D M hb) = x.Work.out (x.last D) := by
  have h : (x.full D M hb).run x.z.f = (x.last D).run x.z.f := by
    rw [x.full_eq D M hb]
    exact run_after x.z.f x.setup (x.sweep D) (D x.layer.action x.layer.kernel)
  exact congrArg x.Work.wire h

theorem parent_entry (b e : x.Parent) : x.parents D b e = (x.cell D b e).run x.z.f :=
  matrix_apply (x.cell D) x.z.f b e

theorem missing (b e : x.Parent) (h : x.align b e = none) :
    x.parents D b e = none := by
  unfold align at h
  rw [parent_entry]
  unfold cell OrbitLayer.align
  erw [h]
  rfl

theorem present (b e : x.Parent) (t : GeneratorCoset x.z.H) (h : x.align b e = some t) :
    x.parents D b e = shrink x.z.base (GeneratorCoset.merge (x.Work.results (x.trial D b t.rep))) := by
  unfold align at h
  rw [parent_entry]
  unfold cell OrbitLayer.align
  erw [h]
  exact x.Work.collect_output _

end Stage


end GI.Quartic.TableRAM.Primitive.Abelian

