module

public import Isomorphism.SingleExponential.Auxiliary.Site.Scalar
public import Isomorphism.SingleExponential.Auxiliary.Site.Response
public import Isomorphism.SingleExponential.Affine.Scalar
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Recode

@[expose] public section

/-!
# Both label tables of a projected problem

The original-domain table contains identity extensions on the
omitted factors. The short-domain table uses ranks within the
selected letters. The two tables come from the very same list.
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
open GI.Position.Equalizer

section

variable {w : Site} {k : ℕ} (d : Forest.Display w.x (Fin k)) (r : Finset (Fin k))

abbrev projected :=
  (Ordered.number (Positions.numbers (d.domain r).card)).permCongrHom.toMonoidHom.comp
    (d.action r)

abbrev extended := w.u.comp (d.parts.block r).subtype

theorem projected_faithful : Function.Injective (projected d r) :=
  (Ordered.number (Positions.numbers _)).permCongrHom.injective.comp (d.faithful r)

theorem extended_faithful : Function.Injective (extended d r) :=
  w.faithful.comp (d.parts.block r).subtype_injective

end

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {k : α → ℕ} {d : ∀ i, Forest.Display (w i).x (Fin (k i))}
    {r : ∀ i, Finset (Fin (k i))}

namespace Visible

variable (h : Visible Γ w) (v : Shown Γ d r)
include h v

theorem extended :
    PermList Γ (fun i => ((d i).gens (r i)).map (Site.extended (d i) (r i))) := by
  apply Word.congr (Atom.Probe.mapTables (l := fun i => (w i).x.localList)
    (fun i g => (w i).u ((d i).parts.mask (r i) g).val) h.count (h.masked v))
  intro i
  dsimp only
  rw [Forest.Display.gens,List.map_map]
  rfl

theorem restricted :
    PermList Γ (fun i => ((d i).gens (r i)).map ((d i).action (r i))) := by
  let m := fun i => (w i).x.localList.length
  have a := Shown.restrict (Shown.liftFin v m)
    (fun z => (d z.1).parts.mask (r z.1) ((w z.1).x.localList.get z.2)) (h.masked v)
  apply Word.congr (Atom.Probe.mapTables (l := fun i => (w i).x.localList)
    (fun i g => (d i).action (r i) ((d i).parts.mask (r i) g)) h.count a)
  intro i
  dsimp only
  rw [Forest.Display.gens,List.map_map]
  rfl

theorem projected :
    PermList Γ (fun i => ((d i).gens (r i)).map (Site.projected (d i) (r i))) :=
  Word.congr (h.restricted v) fun i =>
    (Scalar.ordered ((d i).gens (r i)) ((d i).action (r i))).symm

omit h in
theorem child_degree : Num Γ (fun i => Fintype.card (Fin ((d i).domain (r i)).card)) :=
  (Shown.degree v).congr fun _ => (Fintype.card_fin _).symm

theorem recode :
    EqualizerRAM.Convert Γ (fun i => Site.projected (d i) (r i))
      (fun i => Site.extended (d i) (r i)) :=
  SelectionRAM.recode _ _ (fun i => projected_faithful (d i) (r i))
    (fun i => extended_faithful (d i) (r i)) (fun i => (d i).gens (r i))
    (fun i => (d i).gens_top (r i)) (child_degree v) h.display.degree
    (h.projected v) (h.extended v)

end Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site
