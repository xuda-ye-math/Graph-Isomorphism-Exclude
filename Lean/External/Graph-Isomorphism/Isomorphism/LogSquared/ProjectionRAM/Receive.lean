module

public import Isomorphism.LogSquared.ProjectionRAM.Send
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Replies

@[expose] public section

/-! # Converting the full string answer back to the original paired coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Window
open GI.RAM.Quartic GI.RAM.ShortRead
namespace WindowCall
variable {v : ∀ i, Faithful.Input (d i)}


theorem plain_reply {s : ℕ} (r : Option (GeneratorCoset (Perm s))) :
    (Payload.cosetCodec s).option.put r = Pullback.reply (MonoidHom.id (Perm s)) r := by
  unfold Pullback.reply
  cases r <;> simp only [Option.map_none,Option.map_some,GeneratorCoset.project,
    MonoidHom.coe_id,List.map_id,id_eq]

theorem receive (h : Word Γ (fun i => (v i).payload.encode))
    (r : ∀ i, (task (v i)).Reply) (hr : Word Γ (fun i => (task (v i)).respond (r i))) :
    Word Γ (fun i => (v i).encodeReply (GI.Faithful.Window.restore (v i) (r i))) := by
  obtain ⟨hn,hp⟩ := source_word (v := v) h
  obtain ⟨gens,rep⟩ := mapped (v := v) h
  let u := fun i => (v i).cover.group.subtype
  let m := fun i => MonoidHom.id (Perm ((v i).degree * (v i).degree))
  have he : Word Γ (fun i => Pullback.coset ((m i).comp (action (v i))) (source (v i))) :=
    Word.append gens rep
  have t := Jobs.ChartRAM.Replies.pullAnswer (fun i => Wreath.square (u i)) m
    (fun i => Wreath.square_injective _ (v i).cover.group.subtype_injective)
    (fun _ => Function.injective_id) (hn.add hn) (hn.mul hn)
    (fun i => action (v i)) (fun i => source (v i)) r hp he
    (hr.congr fun i => plain_reply (r i))
  exact GI.RAM.QuarticProjection.Cyclic.project u (fun i => (v i).cover.group.subtype_injective)
    (fun i => (v i).domain.member) (fun i => (v i).domain.member_iff)
    (fun i => GI.Faithful.Window.lift (v i) (r i)) hn t

end WindowCall

end GI.LogSquared.ProjectionRAM
end
