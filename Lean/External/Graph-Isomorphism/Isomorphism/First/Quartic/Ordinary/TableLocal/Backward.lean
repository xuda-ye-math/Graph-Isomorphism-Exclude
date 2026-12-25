module

public import Isomorphism.First.Quartic.Ordinary.TableLocal.Question
public import GIMachine.Quartic.Affine.TopOnly.Columns

@[expose] public section

/-!
# Paired lifts of split base letters

The reverse map is the semantic preimage algorithm on the two numbered
product actions. Its paired input has one column per original product
generator. In particular the auxiliary generators appear once, after
the columns of the numbered group.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.TableLocal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

section One

variable {d s : ℕ} {G : Type} [Group G] {R : Numbered d s G} (S : Split R) (w : Tables.Question d G)

abbrev oldBase (R : Numbered d s G) (w : Tables.Question d G) := Tables.addAuxiliary R w.extra
abbrev newBase := Tables.addAuxiliary S.head (S.auxiliary w.extra)
abbrev imageMap := (newBase S w).action.comp (S.embed w.extra)

theorem image_apply (g : G) (z : w.extra.group) :
    imageMap S w (g,z) =
      Lift.block S.b (S.t + w.extra.degree) (S.top g,
        Lift.block S.t w.extra.degree (S.localAction g,z.val)) := rfl

end One

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {R : ∀ i, Numbered (d i) (s i) (G i)} {S : ∀ i, Split (R i)}
    {w : ∀ i, Tables.Question (d i) (G i)}

namespace Visible

variable (h : Visible Γ R S w)

include h

theorem oldSize : Num Γ (fun i => s i + (w i).extra.degree) := h.degree.add h.auxiliary

theorem newSize : Num Γ (fun i => (S i).b + ((S i).t + (w i).extra.degree)) :=
  h.topSize.add (h.localSize.add h.auxiliary)

theorem leftImage : PermList Γ (fun i =>
    ((R i).gens.map (MonoidHom.inl _ _)).map (imageMap (S i) (w i))) := by
  let l := fun i => (R i).gens
  let n := fun i => (l i).length
  have t := Atom.Probe.entries (l := l) (f := fun i => (S i).top) h.top h.topSize
  have b := Atom.Probe.entries (l := l) (f := fun i => (S i).localAction) h.small h.localSize
  have a := h.liftFin n
  have v := ShortRead.block_table a.localSize a.auxiliary b (Scan.Table.identity a.auxiliary)
  have z := ShortRead.block_table a.topSize (a.localSize.add a.auxiliary) t v
  have c := Atom.Probe.count (l := l) (f := fun i => (S i).top) h.top
  have p := Atom.Probe.mapTables (l := l)
    (fun i g => imageMap (S i) (w i) (g,1)) c z
  apply Word.congr p
  intro i
  simp only [List.map_map]
  rfl

theorem rightImage : PermList Γ (fun i =>
    ((w i).extra.gens.map (MonoidHom.inr _ _)).map (imageMap (S i) (w i))) := by
  let l := fun i => (w i).extra.gens
  let n := fun i => (l i).length
  have u := Atom.Probe.entries (l := l) (f := fun i => (w i).extra.group.subtype)
    h.extra h.auxiliary
  have a := h.liftFin n
  have v := ShortRead.block_table a.localSize a.auxiliary (Scan.Table.identity a.localSize) u
  have z := ShortRead.block_table a.topSize (a.localSize.add a.auxiliary)
    (Scan.Table.identity a.topSize) v
  have c := Atom.Probe.count (l := l) (f := fun i => (w i).extra.group.subtype) h.extra
  apply Word.congr (Atom.Probe.mapTables (l := l)
    (fun i g => Lift.block (S i).b ((S i).t + (w i).extra.degree)
      (1,Lift.block (S i).t (w i).extra.degree (1,g.val))) c z)
  intro i
  simp only [List.map_map,Function.comp_def,MonoidHom.inr_apply,image_apply,map_one]
  rfl

theorem imageGens : PermList Γ (fun i =>
    (oldBase (R i) (w i)).gens.map (imageMap (S i) (w i))) := by
  apply Word.congr (h.leftImage.append h.rightImage)
  intro i
  dsimp only [oldBase,Tables.addAuxiliary,productGenerators]
  rw [List.map_append]

theorem back (z : ∀ i, (S i).top.range × ((S i).auxiliary (w i).extra).group)
    (hz : Scan.Table Γ (fun i => (newBase (S i) (w i)).action (z i))) :
    Scan.Table Γ (fun i =>
      (oldBase (R i) (w i)).action ((S i).back (w i).extra (z i))) :=
  Affine.TopOnly.Columns.pick (fun i => (oldBase (R i) (w i)).action)
    (fun i => (newBase (S i) (w i)).action) (fun i => (S i).embed (w i).extra)
    (fun i => (oldBase (R i) (w i)).gens) h.oldSize h.newSize
    h.productGens h.imageGens z hz

end Visible

end GI.Quartic.OrdinaryRAM.TableLocal
