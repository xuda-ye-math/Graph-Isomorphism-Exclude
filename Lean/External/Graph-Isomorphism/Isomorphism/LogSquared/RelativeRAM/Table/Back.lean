module

public import Isomorphism.LogSquared.RelativeRAM.Table.One

@[expose] public section

/-! # Restoring the reply under the restricted embedding -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

variable {α : Type} {Γ : Formula.Context α} {x : α → Fiber}
open GI.RAM.ShortRead
variable (a b : ∀ i, (x i).Coset)

namespace Coordinates
variable (h : Coordinates Γ x)
include h

theorem projected (ha : Word Γ (fun i => (x i).coset (a i))) :
    Word Γ (fun i => Pullback.coset
      (((x i).raw (a i) (b i)).onSource.comp (Wreath.map (Fin 1) (x i).data.embed))
      (Wide.Room.copy (a i))) := by
  apply (h.joint_coset a b a ha).congr
  intro i
  exact projected_coset
    (((x i).raw (a i) (b i)).onSource.comp (Wreath.map (Fin 1) (x i).data.embed))
    (Tables.Pair.embed (x i).H) (a i)

theorem read (ha : Word Γ (fun i => (x i).coset (a i)))
    (z : ∀ i, ((x i).ticket (a i) (b i)).val.Reply)
    (hz : Word Γ (fun i => ((x i).ticket (a i) (b i)).val.wireReply (z i))) :
    Word Γ (fun i => (x i).reply ((x i).back (a i) (b i) (z i))) := by
  let r := fun i => (x i).raw (a i) (b i)
  let u := fun i => Wreath.numbered 1 (x i).D.base.action
  let v := fun i => (r i).onSource
  let θ := fun i => Wreath.map (Fin 1) (x i).data.embed
  let y := fun i => (x i).data.receive (Wide.Room.copy (a i)) (Wide.Room.copy (b i))
    le_rfl (x i).room.one.limit (x i).D.base (x i).relations (z i)
  apply remove_point (fun i => (x i).D.base) y h.size
  apply restore_word u v θ (fun i => (r i).relations) (fun i => Wide.Room.copy (a i))
    ((Num.const Γ 1).add ((Num.const Γ 1).mul h.size)) (h.shape a b).degree
    (fun i => Wreath.numbered_injective 1 _ (x i).D.base.injective)
    (fun i => (r i).onSource_injective)
    z (h.letters a b) (full_coset (fun i => (x i).D.base) a h.size ha)
    (h.projected a b ha) hz (fun i => Wreath.kerGenerators 1 (x i).relations)
  let m := fun i => (⟨(x i).relations,1⟩ : GeneratorCoset (x i).H)
  have p := GI.Quartic.OrdinaryRAM.Regular.Rows.Paired.all
    (fun i => (x i).D.base.action) (fun i => (x i).relations) h.size h.relations
  have all := full_coset (fun i => (x i).D.base) m h.size p
  have c := Pullback.parts u (fun i => Wide.Room.copy (m i))
    ((Num.const Γ 1).add ((Num.const Γ 1).mul h.size)) all
  apply Word.congr c.1
  intro i
  exact congrArg (fun l => (Codec.permutation (1+1*(x i).s)).list.put
    (l.map (u i))) (Job.one_relations (x i).relations).symm

end Coordinates

end GI.LogSquared.Wide.Wire.RelativeRun
end
