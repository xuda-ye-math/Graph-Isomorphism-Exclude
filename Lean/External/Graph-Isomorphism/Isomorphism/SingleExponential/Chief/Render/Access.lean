module

public import Isomorphism.SingleExponential.Chief.Render.Small
public import Isomorphism.SingleExponential.Chief.Render.Color
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Motions

@[expose] public section

/-!
# Reading local tables and their copies in the displayed position order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
attribute [local irreducible] Frame.Chief.letterCount

open Mixed.EvaluationRAM.Header Mixed LabelScheme

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

namespace Parsed

variable (h : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
include h s

theorem smallTable (a : ∀ i, ((z i).atom (r i)).Small)
    (ha : Active Γ z (fun i => (a i).val)) :
    LocalTable Γ (fun i => ((z i).atom (r i)).shortEntries (.inl (a i))) :=
  ⟨h.sizeSmall a ha s,h.oneSmall a ha s,h.mulSmall a ha s⟩

theorem entryTable (a : ∀ i, ((z i).atom (r i)).Address) (ha : Sites Γ z r a) :
    LocalTable Γ (fun i => ((z i).atom (r i)).shortEntries (a i)) := by
  obtain ⟨P,hp,⟨b,hb,eb⟩,⟨j,t,_,_,et⟩⟩ := h.splitSites a ha
  apply LocalTable.split hp
  · let e := @Subtype.val α P
    exact ((h.reindex e).smallTable (s.reindex e) b hb).congr fun i =>
      congrArg ((z i.val).atom (r i.val)).shortEntries (congrFun eb i).symm
  apply LocalTable.identity
  intro i
  exact (congrArg ((z i.val).atom (r i.val)).shortEntries (congrFun et i)).trans
    (((z i.val).atom (r i.val)).shortEntries_large ⟨⟨j i,(t i).1⟩,(t i).2⟩)

end Parsed

namespace Parsed

variable (h : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (g : ∀ i, ((z i).atom (r i)).group)
include h s

theorem evalTable (a : ∀ i, ((z i).atom (r i)).Address) (ha : Sites Γ z r a) :
    LocalTable Γ (fun i => Header.values ((z i).evalCell (r i) (g i)) (a i)) :=
  h.entryTable s a ha

theorem access : Access Γ (fun i => (z i).evalCell (r i) (g i)) where
  count := h.addresses.count
  copies i := ((z i).atom (r i)).shortEntries_copies
  same {_} {_} {e} inc :=
    (h.weaken inc).sameColor (Word.pull s e inc.port inc.value)
  length {_} {_} {e} inc a ha :=
    ((h.weaken inc).evalTable (Word.pull s e inc.port inc.value)
      (fun i => g (e i)) a ha).length.congr fun _ => List.length_map _
  unit {_} {_} {e} inc a ha :=
    ((h.weaken inc).evalTable (Word.pull s e inc.port inc.value)
      (fun i => g (e i)) a ha).unit
  multiply {_} {_} {e} inc a ha :=
    ((h.weaken inc).evalTable (Word.pull s e inc.port inc.value)
      (fun i => g (e i)) a ha).multiply

end Parsed

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
