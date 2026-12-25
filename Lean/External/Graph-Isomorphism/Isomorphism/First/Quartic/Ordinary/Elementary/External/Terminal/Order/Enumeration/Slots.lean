module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Parsed

@[expose] public section

/-!
# Filtering active slots in their displayed order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

open Mixed.EvaluationRAM.Header Mixed LabelScheme

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row)

abbrev place (a : z.C.activeSlots) := (z.C.activeRank a).val
abbrev smallKey (a : (z.atom r).Small) := z.place a.val
abbrev bigKey (a : (z.atom r).Big) := z.place a.val

omit [Nontrivial z.M.V] in
theorem place_injective : Function.Injective z.place :=
  Fin.val_injective.comp z.C.activeRank.injective

theorem small_injective : Function.Injective (z.smallKey r) :=
  z.place_injective.comp Subtype.val_injective

theorem big_injective : Function.Injective (z.bigKey r) :=
  z.place_injective.comp Subtype.val_injective

end Point

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

namespace Active

variable {a b : ∀ i, (z i).C.activeSlots}

omit [∀ i, Nontrivial (z i).M.V] in
theorem key (ha : Active Γ z a) : Num Γ (fun i => (z i).place (a i)) :=
  ha.rank (fun i => (z i).C.activeRows_spec)

omit [∀ i, Nontrivial (z i).M.V] in
theorem make (t : Num Γ (fun i => (z i).place (a i))) : Active Γ z a :=
  ⟨fun i => (z i).C.activeRank (a i),t,fun i => (z i).C.activeRows_spec.get_rank _⟩

omit [∀ i, Nontrivial (z i).M.V] in
theorem equal (ha : Active Γ z a) (hb : Active Γ z b) :
    Num Γ (fun i => bit (a i = b i)) :=
  (bit_eq_num ha.key hb.key).congr fun i => congrArg bit (propext (z i).place_injective.eq_iff)

omit [∀ i, Nontrivial (z i).M.V] in
theorem all : Active (Γ.bindFin fun i => (z i).C.activeRows.length) (fun i => z i.1)
    (fun i => (z i.1).C.activeRows.get i.2) :=
  ⟨Sigma.snd,Num.finIndex _ _,fun _ => rfl⟩

end Active

namespace Parsed

variable (h : Parsed Γ z r)
include h

theorem slots : Coded Γ (fun i => (z i).place) (fun i => (z i).C.activeRows) :=
  Coded.make h.shown.layers.activeLength (Active.key (Active.all (z := z) (Γ := Γ)))

theorem flags :
    Num (Γ.bindFin fun i => (z i).C.activeRows.length)
      (fun v => bit (((z v.1).atom (r v.1)).large ((z v.1).C.activeRows.get v.2))) :=
  h.large (under Γ _) _ (Active.all (z := z))

theorem small : Coded Γ (fun i => (z i).smallKey (r i)) (fun i => ((z i).atom (r i)).smallList) :=
  Coded.select (p := fun i x => ¬ ((z i).atom (r i)).large x) h.slots
    (fun i => (z i).place_injective) (bit_not h.flags)

theorem big : Coded Γ (fun i => (z i).bigKey (r i)) (fun i => ((z i).atom (r i)).bigList) :=
  Coded.select (p := fun i => ((z i).atom (r i)).large) h.slots
    (fun i => (z i).place_injective) h.flags

theorem allSmall :
    Active (Γ.bindFin fun i => ((z i).atom (r i)).smallList.length) (fun i => z i.1)
      (fun i => (((z i.1).atom (r i.1)).smallList.get i.2).val) :=
  Active.make h.small.entries

theorem allBig :
    Active (Γ.bindFin fun i => ((z i).atom (r i)).bigList.length) (fun i => z i.1)
      (fun i => (((z i.1).atom (r i.1)).bigList.get i.2).val) :=
  Active.make h.big.entries

theorem toSmall (a : ∀ i, ((z i).atom (r i)).Small)
    (ha : Active Γ z (fun i => (a i).val)) :
    Spectral.At Γ (fun i => ((z i).atom (r i)).smallList) a :=
  h.small.find (fun i => (z i).small_injective (r i))
    (fun i => ((z i).atom (r i)).split.smallList_nodup _) ha.key
    (fun i => ((z i).atom (r i)).smallList_full _)

end Parsed

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
