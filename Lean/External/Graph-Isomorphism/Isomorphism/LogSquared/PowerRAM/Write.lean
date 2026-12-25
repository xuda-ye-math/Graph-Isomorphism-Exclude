module

public import Isomorphism.LogSquared.PowerRAM.Crossing

@[expose] public section

/-! # Writing a possibly wide wreath through a faithful scope -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.PowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.FactorPlay
namespace Ready
variable {a : α → Crossing} (t : Ready Γ a)
include t

theorem pair (g : ∀ i, (a i).Source)
    (hg : Scan.Table Γ (fun i => Blocks.number (a i).x.D.base (a i).q (g i))) :
    Scan.Table Γ (fun i => (a i).joint (g i)) := by
  let n := fun i => (a i).q
  have rows := GI.Quartic.TableRAM.rows (fun i => (a i).x.D.base) g t.coord.size t.count hg
  have b := t.pull (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  let y := fun j : Σ i, Fin (n i) => (g j.1).base j.2
  have p := b.coord.transfer (fun j => (a j.1).x.S.top) b.coord.split.topSize b.coord.split.top y rows.base
  have l := b.coord.transfer (fun j => (a j.1).x.S.localAction) b.coord.split.localSize b.coord.split.small y rows.base
  exact t.shape.pair (z := fun i => (a i).θ (g i)) ⟨rows.outer,p⟩ ⟨rows.outer,l⟩

theorem coset (c : ∀ i, GeneratorCoset (a i).Source)
    (hc : Word Γ (fun i => (a i).input (c i))) :
    Word Γ (fun i => Pullback.coset (a i).joint (c i)) :=
  map_coset (fun i => Blocks.number (a i).x.D.base (a i).q) (fun i => (a i).joint) c t.cost
    (fun {_ _ _} inc => (t.pull inc).pair) hc

theorem letters : PermList Γ (fun i => (a i).raw.relations.map (a i).raw.onSource) :=
  top_relations t.shape (PermList.empty _)

theorem operand (c : ∀ i, GeneratorCoset (a i).Source)
    (hc : Word Γ (fun i => (a i).input (c i))) :
    Word Γ (fun i => Pullback.coset (a i).raw.onSource ((a i).x.data.operand (c i))) := by
  apply close_word (fun i => (a i).raw.onSource) (fun i => (a i).x.data.rels (a i).q)
    (fun i => (c i).project (a i).θ) t.shape.degree t.letters
  apply (t.coset c hc).congr
  intro i
  simp only [Crossing.joint,Pullback.coset,GeneratorCoset.project,List.map_map]
  rfl

theorem unpacked : Word Γ (fun i => (a i).raw.encode) := by
  apply GI.Quartic.TableRAM.encode t.shape _ (PermList.empty _) (PermList.empty _) _
    (t.operand _ t.left) (t.operand _ t.right)
  · apply Word.congr t.coord.split.top
    intro i
    let S := (a i).x.S
    change _ = (Codec.permutation _).list.put
      ((((a i).x.R.gens.map S.top.rangeRestrict).map S.head.action.rangeRestrict).map
        S.head.action.range.subtype)
    rw [List.map_map,List.map_map]
    rfl
  apply Word.congr t.coord.split.small
  intro i
  let S := (a i).x.S
  change _ = (Codec.permutation _).list.put
    (((a i).x.R.gens.map S.localAction.rangeRestrict).map S.localAction.range.subtype)
  rw [List.map_map]
  rfl

theorem write : Word Γ (fun i => (a i).call.val.val.encode) :=
  packed_word (u := fun i => (a i).raw) t.unpacked

end Ready

end GI.LogSquared.Wide.Wire.PowerPlay
end
