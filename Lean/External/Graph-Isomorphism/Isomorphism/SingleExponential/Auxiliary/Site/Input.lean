module

public import GIMachine.Auxiliary.SingleExponential.Double.Prepared
public import Isomorphism.SingleExponential.Auxiliary.Projection.Read
public import Isomorphism.SingleExponential.Auxiliary.Central.Restriction
public import Isomorphism.SingleExponential.Auxiliary.Forest.Tables

@[expose] public section

/-!
# The normalized comparison and its matrix input

The original job uses a projective section over its native field.
For the current subgroup take the sign-corrected section and
restrict scalars to the prime field. The tail still uses the
original choice of native section.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

scoped instance finiteGroup (j : Job) : Finite j.charged.G := j.charged.D.finite

variable (j : Job) (x : Frame Forest.history j.charged) (d : Forest.Displayed x)

include d in
theorem normalized : Forest.Series x.K := by
  cases d with
  | trivial _ => exact Forest.Series.trivial _
  | product _ _ e _ _ _ _ => exact e.series.transport (Forest.actionEquiv x).symm

def atFrame : Site := ⟨j,x,j.choice,j.signed x.K (normalized j x d)⟩

abbrev u (w : Site) := w.j.u.comp w.x.K.subtype

theorem faithful (w : Site) : Function.Injective w.u :=
  w.j.faithful.comp w.x.K.subtype_injective

abbrev F (w : Site) := ZMod w.j.p
abbrev M (w : Site) := RowEnd w.F w.j.V
abbrev operator (w : Site) (g : w.x.K) := rowUnit (w.localPair.D.action.act g)
abbrev shiftUnit (w : Site) := rowUnit ((w.lift.action.act w.x.z).restrictScalars w.F)

structure Visible {α : Type} (Γ : Formula.Context α) (w : α → Site) : Prop where
  display : Double.Display Γ (fun i => (w i).j)
  labels : PermList Γ (fun i => (w i).x.localList.map (w i).u)
  tail : Scan.Table Γ (fun i => (w i).j.u (w i).x.z)
  choice : ∀ i, (w i).lift = (w i).j.choice
  signed : ∀ i, ∃ hs : Forest.Series (w i).x.K, (w i).signed = (w i).j.signed (w i).x.K hs

namespace Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}

theorem of_frame (j : α → Job) (x : ∀ i, Frame Forest.history (j i).charged)
    (d : ∀ i, Forest.Displayed (x i))
    (h : Double.Display Γ j) (hl : PermList Γ (fun i => (x i).l.map (j i).u))
    (ht : Scan.Table Γ (fun i => (j i).u (x i).z)) :
    Visible Γ (fun i => atFrame (j i) (x i) (d i)) := by
  refine ⟨h,?_,ht,fun _ => rfl,fun i => ⟨_,rfl⟩⟩
  apply Word.congr hl
  intro i
  dsimp only
  erw [← (x i).local_map,List.map_map]
  rfl

variable (h : Visible Γ w)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) : Visible Δ (fun i => w (e i)) :=
  ⟨⟨h.display.degree.weaken f,h.display.budget.weaken f,h.display.data.weaken f⟩,
    Word.weaken h.labels f,Word.weaken h.tail f,fun i => h.choice (e i),fun i => h.signed (e i)⟩

theorem reindex (e : β → α) : Visible (Γ.reindex e) (fun i => w (e i)) :=
  h.weaken (e := e) ⟨id,fun _ _ => rfl⟩

theorem liftFin (m : α → ℕ) :
    Visible (Γ.bindFin m) (fun z => w z.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem read : Double.Read Γ (fun i => (w i).j) := h.display.read

theorem space : Shown Γ (fun i => (w i).j.b) := ⟨h.read.prime,h.read.width⟩

theorem source : Word Γ (fun i => vector (w i).j.b (w i).source) := h.read.source

theorem shift : Word Γ (fun i => vector (rowEndBasis (w i).j.b) (w i).shiftUnit.val) := by
  apply h.space.pack
  apply (h.read.choice h.display.degree (fun i => (w i).x.z) h.tail).congr
  intro i
  rw [shiftUnit,h.choice]
  exact (columns_eq _ _ _).symm

theorem target : Word Γ (fun i => vector (w i).j.b (w i).target) :=
  h.space.eval _ (BasisRAM.inverse h.space.endRing (fun i => (w i).shiftUnit) h.shift)
    _ h.read.target

theorem action (g : ∀ i, (w i).x.K) (hg : Scan.Table Γ (fun i => (w i).u (g i))) :
    Word Γ (fun i => vector (rowEndBasis (w i).j.b) ((w i).operator (g i)).val) := by
  choose hs e using h.signed
  have m := h.read.signed h.display.degree (fun i => (w i).x.K) hs
    (fun i => (w i).x.localList) (fun i => (w i).x.local_top) h.labels g hg
  apply h.space.pack
  apply m.congr
  intro i
  rw [operator,localPair,e]
  exact (columns_eq _ _ _).symm

end Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site
