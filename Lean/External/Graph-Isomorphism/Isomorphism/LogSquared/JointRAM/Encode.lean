module

public import Isomorphism.LogSquared.JointRAM.Transport

@[expose] public section

/-! # Writing the short split request in physical format -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.JointPlay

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

open GI.LogSquared.Wide.Wire.FactorPlay
open GI.Quartic.TableRAM.Primitive (Parsed parse)
open GI.Quartic.TableRAM.Primitive

open GI.Quartic.TableRAM (Session)
open GI.RAM.ShortRead
namespace Sent
variable {a : α → Channel} (t : Sent Γ a)
include t

theorem letters : PermList Γ (fun i => (a i).raw.relations.map (a i).raw.onSource) :=
  top_relations t.shape (PermList.empty _)

theorem operand (c : ∀ i, GeneratorCoset (a i).w.Source)
    (hc : Word Γ (fun i => (a i).input (c i))) :
    Word Γ (fun i => Pullback.coset (a i).raw.onSource ((a i).data.operand (c i))) := by
  apply close_word (fun i => (a i).raw.onSource) (fun i => (a i).data.rels (a i).w.q)
    (fun i => (c i).project (a i).θ) t.shape.degree t.letters
  apply (t.coset c hc).congr
  intro i
  simp only [Channel.joint,Pullback.coset,GeneratorCoset.project,List.map_map]
  rfl

theorem unpacked : Word Γ (fun i => (a i).raw.encode) := by
  apply GI.Quartic.TableRAM.encode t.shape _ (PermList.empty _) (PermList.empty _) _
    (t.operand _ t.left) (t.operand _ t.right)
  · apply Word.congr t.split.top
    intro i
    let S := (a i).S
    change _ = (Codec.permutation _).list.put
      ((((a i).R.gens.map S.top.rangeRestrict).map S.head.action.rangeRestrict).map
        S.head.action.range.subtype)
    rw [List.map_map,List.map_map]
    rfl
  apply Word.congr t.split.small
  intro i
  let S := (a i).S
  change _ = (Codec.permutation _).list.put
    (((a i).R.gens.map S.localAction.rangeRestrict).map S.localAction.range.subtype)
  rw [List.map_map]
  rfl

theorem write : Word Γ (fun i => (a i).call.val.val.encode) :=
  packed_word (u := fun i => (a i).raw) t.unpacked

end Sent

end GI.LogSquared.Wide.Wire.JointPlay
end
