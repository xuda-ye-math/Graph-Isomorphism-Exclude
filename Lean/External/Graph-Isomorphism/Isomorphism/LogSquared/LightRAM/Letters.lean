module

public import Isomorphism.LogSquared.LightRAM.Transversal
public import Isomorphism.SingleExponential.Auxiliary.Letters

@[expose] public section

/-! # Renumber the pure generators on the active positions only -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Equalizer GI.Position.Batches.Mixed
open EqualizerRAM

namespace Letters

variable (b : RowCut)

abbrev d := b.x.N.R.listedDomain b.I

def embed : Fin (Fintype.card b.I) ↪ Fin b.x.width where
  toFun l := Fin.castAdd b.x.B.b (Ordered.number b.x.d (Ordered.slot (d b) l).val)
  inj' _ _ h := by
    apply (Ordered.slot (d b)).injective
    apply Subtype.ext
    apply (Ordered.number b.x.d).injective
    apply Fin.ext
    exact congrArg (fun j : Fin b.x.width => j.val) h

theorem offsets_eq :
    offsets (embed b) = (b.x.N.R.listed b.I).map (fun i => (Ordered.number b.x.d i.val).val) := by
  change _ = (d b).points.map _
  rw [← Ordered.listing,List.map_map]
  rfl

theorem restrict (g : b.M) (j : Fin (Fintype.card b.I)) :
    b.f g (embed b j) =
      embed b (Ordered.outer (trim b.x.N.A.action b.I) (d b) g j) := by
  change cover b.x.d b.x.N.R.domain b.x.B.v g.val
    (Fin.castAdd b.x.B.b (Ordered.number b.x.d (Ordered.slot (d b) j).val)) = _
  rw [left]
  apply congrArg (Fin.castAdd b.x.B.b)
  apply (Ordered.slot b.x.d).injective
  rw [Ordered.outer_apply]
  change _ = (Ordered.number b.x.d).symm (Ordered.number b.x.d _)
  rw [Equiv.symm_apply_apply,Ordered.outer_apply]
  exact congrArg (b.x.N.A.action g.val).outer ((Ordered.number b.x.d).symm_apply_apply _)

theorem slots {aux : GI.RAM.Auxiliary.SingleExponential.Solver} {α : Type} {Γ : Context α} {b : α → RowCut}
    (h : Visible aux Γ (fun i => (b i).x))
    (hs : Cover.Shown Γ (fun i => Cover.board (b i).x.x) (fun i => (b i).I)) :
    Slots Γ (fun i => embed (b i)) := by
  apply Slots.ofWord h.total
  exact (Cover.listed (a := fun i => (b i).x.x) hs).congr fun i =>
    congrArg Codec.nat.list.put (offsets_eq _).symm

end Letters

open GI.RAM.Auxiliary.SingleExponential
variable {aux : Solver} {α : Type} {Γ : Context α} {s : α → Slice} {t : α → Task}

namespace Display

variable (h : Display aux Γ s)
include h

theorem numbered :
    PermList Γ (fun i => (s i).gens.map ((s i).request 1).job.numberedAction) := by
  let n := fun i => (s i).gens.length
  have w := Atom.Probe.entries (l := fun i => (s i).gens) (f := fun i => (s i).u)
    h.pure h.visible.total
  apply Atom.Probe.mapTables (l := fun i => (s i).gens)
  · exact Atom.Probe.count (f := fun i => (s i).u) h.pure
  apply ((Letters.slots (b := fun i => (s i).b) h.visible h.shown).liftFin n).restrict w
  exact fun z => Letters.restrict (s z.1).b ((s z.1).inclusion ((s z.1).gens.get z.2))

end Display

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
