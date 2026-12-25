module

public import Isomorphism.SingleExponential.Auxiliary.SmallTable.Packet
public import GIMachine.First.Direct.Mask.Majority
public import GIMachine.First.Affine.Chart.Points

@[expose] public section

/-!
# The visible copied action

Read the two coordinates of a copied letter, leave the first fixed,
and apply a permutation from the compressed list to the second.
The parent map forgets the first coordinate.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Tables
open GI.Tables.SingleExponential

open GI.Quartic.TableRAM GI.Quartic.TableRAM.Primitive
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.RAM.ShortRead
open GI.Tables.Fixed GI.Tables.Label

namespace Visible

variable {α : Type} {Γ : Formula.Context α} {q : α → Problem} (h : Visible Γ q)

include h

theorem size : Num Γ (fun i => ((q i).s+1)*(q i).s) :=
  (h.degree.add (Num.const _ 1)).mul h.degree

theorem parent : Word Γ (fun i => (Codec.nat.vector (((q i).s+1)*(q i).s)).put
    (fun j => ((Plan.layer (q i).number).parent j).val)) := by
  let n := fun i => ((q i).s+1)*(q i).s
  have hx := First.Affine.Chart.coordinates (Γ := Γ.bindFin n)
    (m := fun z => (q z.1).s+1) (n := fun z => (q z.1).s)
    Sigma.snd (h.degree.liftFin n) (Num.finIndex Γ n)
  exact Restrict.vector_word (c := fun _ => Codec.nat)
    (f := fun i j => ((Plan.layer (q i).number).parent j).val) h.size hx.2.put

theorem mask : Word Γ (fun i => List.ofFn fun j =>
    decide (j ∈ (Finset.univ : Finset (Fin (((q i).s+1)*(q i).s))))) :=
  First.Direct.Mask.bits (p := fun _ j => j ∈ Finset.univ) h.size
    ((Num.const _ 1).congr fun _ => (bit_true (Finset.mem_univ _)).symm)

theorem copied (g : ∀ i, (q i).G) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Scan.Table Γ (fun i => (Plan.children (q i).number).toPerm (g i)) := by
  let n := fun i => ((q i).s+1)*(q i).s
  let ρ := fun i => Plan.column (q i).number
  have hp : Scan.Table Γ (fun i => (ρ i).toPerm (g i)) := by
    apply Word.congr hg
    intro i
    simp only [ρ,Plan.column,RightAction.toPerm_ofPerm]
    rfl
  obtain ⟨hj,hy⟩ := First.Affine.Chart.coordinates (Γ := Γ.bindFin n)
    (m := fun z => (q z.1).s+1) (n := fun z => (q z.1).s)
    Sigma.snd (h.degree.liftFin n) (Num.finIndex Γ n)
  have ht := (hp.liftFin n).apply (j := fun z => Label.Columns.point z.2) hy
  exact Scan.table h.size (First.Affine.Chart.tagged (h.degree.liftFin n)
    (fun z => Label.Columns.column z.2) hj
    (fun z => (ρ z.1).toPerm (g z.1) (Label.Columns.point z.2)) ht)

theorem points : Scan.Batch Γ (fun i => (q i).base.gens.map
    ((q i).base.action.prod (Plan.children (q i).number).toPerm)) := by
  let l := fun i => (q i).base.gens
  let f := fun i => ⇑(q i).u
  let b := fun i => ⇑(Plan.children (q i).number).toPerm
  let n := fun i => (l i).length
  have count := Atom.Probe.count (l := l) (f := f) h.shortened
  have read := Atom.Probe.entries (l := l) (f := f) h.shortened h.degree
  have vis := h.weaken (Δ := Γ.bindFin n) (f := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have copies := vis.copied (fun z => (l z.1).get z.2) read
  exact First.Direct.Extension.paired l f b h.degree h.size h.shortened
    (Atom.Probe.mapTables (l := l) b count copies)

end Visible

end GI.RAM.Auxiliary.SingleExponential.SmallTable
