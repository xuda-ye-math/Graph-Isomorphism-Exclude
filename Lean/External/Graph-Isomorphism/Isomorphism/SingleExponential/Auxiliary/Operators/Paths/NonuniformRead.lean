module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformBases
public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformLifts
public import GIMachine.Quartic.Affine.Operators.Constants

@[expose] public section

/-!
# Displaying a cell over any named subgroup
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

attribute [local irreducible] vertexNum pairDeck pairAt standardBasis Row.block


namespace Row

variable (r : Row) {H : Type} [Group H] [DecidableEq H]

def install (z : r.a.G) (f : H →* r.K) (hf : Function.Injective f)
    (l : List H) (hl : listGroup l = ⊤) : Components.Entry :=
  (Plane.reindex r.cell (r.plane z) f).entry r.q.D
    (r.q.π.comp (r.K.subtype.comp f))
    (r.q.inj.comp (Subtype.val_injective.comp hf)) l hl

end Row

variable {α β : Type} {Γ : Context α} {Δ : Context β} {r : α → Row}

namespace Seen

variable (h : Seen Γ r)
include h

theorem read {H : α → Type} [∀ i, Group (H i)] [∀ i, DecidableEq (H i)]
    (z : ∀ i, (r i).a.G) (hz : Scan.Table Γ (fun i => (r i).q.u (z i)))
    (f : ∀ i, H i →* (r i).K) (hf : ∀ i, Function.Injective (f i))
    (l : ∀ i, List (H i)) (hl : ∀ i, listGroup (l i) = ⊤)
    (labels : PermList Γ (fun i => (l i).map fun g => (r i).q.u (f i g).val)) :
    Read Γ (fun i => (r i).install (z i) (f i) (hf i) (l i) (hl i)) := by
  let e := fun i => (r i).install (z i) (f i) (hf i) (l i) (hl i)
  have short : PermList Γ (fun i => (e i).listed.map (e i).u) :=
    Word.congr (labels.compressed h.given.degree) fun i => congrArg (Codec.permutation _).list.put
      (Window.compress_map (e i).u (e i).faithful (e i).read.D.correct groupMember_spec (e i).gens)
  let n := fun i => (e i).listed.length
  let k := fun j : Σ i, Fin (n i) => f j.1 ((e j.1).listed.get j.2)
  have hk := Atom.Probe.entries short h.given.degree
  have hn := Atom.Probe.count short
  refine ⟨h.given.algebra.prime, h.ambient.table_word, h.source, h.target z hz,
    h.rowsV, subRows h.spaceU, subRows h.spaceL, h.rowsP, h.rowsR, short, ?_, ?_⟩
  · exact list_map (b := fun i => (r i).ambient) (l := fun i => (e i).listed)
      (f := fun i g => ((r i).cell.liftP (f i g)).val) hn ((h.liftFin n).liftP k hk)
  · exact list_map (b := fun i => (r i).ambient) (l := fun i => (e i).listed)
      (f := fun i g => ((r i).cell.liftR (f i g)).val) hn ((h.liftFin n).liftR k hk)

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
