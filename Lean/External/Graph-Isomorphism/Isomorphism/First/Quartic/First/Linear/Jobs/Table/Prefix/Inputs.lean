module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Framing

@[expose] public section

/-!
# Every active input column of the direct invocation

The auxiliary point action is the second column of a retained
generator. Its row action instead comes from projecting the first
column and recovering the corresponding source permutation.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Preimage

variable {α : Type} {Γ : Context α} {x : α → Link}

theorem Known.labels (k : Known Γ x) :
    PermList Γ (fun i => (x i).D.base.gens.map
      ((x i).E.points (x i).points).toPerm) := by
  apply Word.congr (First.Direct.Extension.right k.size k.degree k.columns)
  intro i
  apply congrArg (Codec.permutation _).list.put
  dsimp only
  erw [List.map_map,Joint.Extension.points,RightAction.toPerm_ofPerm]
  rfl

theorem Known.pointAction (k : Known Γ x) :
    Scan.Batch Γ (fun i => (x i).D.base.gens.map ((x i).D.base.action.prod
      ((x i).E.points (x i).points).toPerm)) :=
  First.Direct.Extension.paired (fun i => (x i).D.base.gens) (fun i => (x i).D.base.action)
    (fun i => ((x i).E.points (x i).points).toPerm)
    (k.size.add k.degree) k.degree k.base k.labels

theorem Known.motion (k : Known Γ x) {b : α → ℕ} (hb : Num Γ b)
    (τ : ∀ i, RightAction (x i).J (Fin (b i)))
    (seen : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ g : ∀ j, (x (e j)).J,
        Scan.Table Δ (fun j => (x (e j)).D.base.action (g j)) →
        Scan.Table Δ (fun j => (τ (e j)).toPerm (g j))) :
    Scan.Batch Γ (fun i => (x i).D.base.gens.map ((x i).D.base.action.prod (τ i).toPerm)) := by
  let l := fun i => (x i).D.base.gens
  let g := fun i => ⇑(x i).D.base.action
  let m := fun i => ⇑(τ i).toPerm
  let n := fun i => (l i).length
  have size := k.size.add k.degree
  have count := Atom.Probe.count (l := l) (f := g) k.base
  have get := Atom.Probe.entries (l := l) (f := g) k.base size
  have each := seen (Δ := Γ.bindFin n) Sigma.fst ⟨some,fun _ _ => rfl⟩
    (fun t => (l t.1).get t.2) get
  exact First.Direct.Extension.paired l g m size hb k.base
    (Atom.Probe.mapTables (l := l) m count each)

end Preimage

namespace Visible

variable {α : Type} {Γ : Context α} {r : Rates} {a : ℕ} {z : α → Scene r a}
    (v : Visible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U)

include v

theorem cap : Num Γ (fun i => (z i).bound) := by
  let price := (Joint.OrderLocator.finalRates r a).localPrice.work
  exact (Cap.fixed_power (v.toHeader.price (fun i => (z i).hd)) price.param).mul
    (Cap.fixed_power ((Num.const Γ 16).add v.input.length) price.size)

theorem motion :
    Scan.Batch Γ (fun i => ((z i).project (h i)).base.gens.map
      (((z i).project (h i)).base.action.prod ((z i).motion (h i)).toPerm)) := by
  apply (v.link h).motion (v.jointRows h) (fun i => (z i).motion (h i))
  intro β Δ e inc g hg
  exact (v.weaken inc).jointAction (fun i => h (e i)) g hg

theorem framed : Labelled.Known Γ (fun i => (z i).problem (h i)) := by
  have data := v.parsed h
  refine ⟨v.degree,v.size.add data.points,data.points,data.clusters,v.jointRows h,
    Num.const Γ 0,data.mode.congr (fun i => ((z i).mode (h i)).symm),
    (Num.const Γ 0).congr (fun i => ((z i).no_mixed (h i)).symm),
    v.cap,data.parent,data.mask,(v.link h).pointAction,v.motion h,?_⟩
  intro β Δ e inc j k hj hk
  exact (v.weaken inc).jointCell (fun i => h (e i)) j k hj hk

end Visible
end GI.Quartic.TableRAM.Primitive

