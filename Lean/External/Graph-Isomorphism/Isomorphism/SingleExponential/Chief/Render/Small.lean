module

public import Isomorphism.SingleExponential.Chief.Render.Cases
public import Isomorphism.SingleExponential.Chief.Render.Entries

@[expose] public section

/-!
# Visible multiplication in the bounded local catalogs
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

abbrev LocalAt (Γ : Context α) {d : α → ℕ} (z : ∀ i, Point (d i))
    [∀ i, Nontrivial (z i).M.V] (r : ∀ i, (z i).Row)
    (a : ∀ i, ((z i).atom (r i)).Address) :=
  Spectral.At Γ (fun i => ((z i).atom (r i)).shortEntries (a i))

namespace LocalAt

variable (a : ∀ i, ((z i).atom (r i)).Small)

theorem toEntry
    (x : ∀ i, ((z i).atom (r i)).SlotValue (((z i).atom (r i)).representative (a i)))
    (hx : Spectral.At Γ (fun i => ((z i).atom (r i)).shortItems
      (((z i).atom (r i)).representative (a i))) x) :
    LocalAt Γ z r (fun i => Sum.inl (a i))
      (fun i => ((z i).atom (r i)).injectAt (a i) (x i)) :=
  hx.throughMap (f := fun i => ((z i).atom (r i)).injectAt (a i))
    (fun i => ((z i).atom (r i)).shortEntries_small (a i)) (fun _ => rfl)

theorem reinsert (u : ∀ i, ((z i).atom (r i)).DataGroup)
    (hu : LocalAt Γ z r (fun i => Sum.inl (a i)) u) (i : α) :
    ((z i).atom (r i)).injectAt (a i) (((z i).atom (r i)).component (a i) (u i)) = u i := by
  obtain ⟨k,_,e⟩ := hu
  exact ((z i).atom (r i)).shortReinsert _ _ (List.mem_iff_get.mpr ⟨k i,e i⟩)

theorem fromEntry (u : ∀ i, ((z i).atom (r i)).DataGroup)
    (hu : LocalAt Γ z r (fun i => Sum.inl (a i)) u) :
    Spectral.At Γ (fun i => ((z i).atom (r i)).shortItems
      (((z i).atom (r i)).representative (a i)))
      (fun i => ((z i).atom (r i)).component (a i) (u i)) :=
  Spectral.At.fromMap hu (f := fun i => ((z i).atom (r i)).injectAt (a i))
    (fun i => ((z i).atom (r i)).shortEntries_small (a i))
    (fun i => ((z i).atom (r i)).shortEntries_unique (a i))
    (fun i => ((z i).atom (r i)).shortItems_full _ _) (reinsert a u hu)

theorem transfer {a b : ∀ i, ((z i).atom (r i)).Address}
    {u : ∀ i, ((z i).atom (r i)).DataGroup}
    (h : LocalAt Γ z r a u)
    (e : ∀ i, ((z i).atom (r i)).table.color (a i) = ((z i).atom (r i)).table.color (b i)) :
    LocalAt Γ z r b u := by
  unfold LocalAt
  have eq := funext fun i => ((z i).atom (r i)).shortEntries_copies _ _ (e i)
  rw [← eq]
  exact h

end LocalAt

namespace Parsed

variable (h : Parsed Γ z r) (a : ∀ i, ((z i).atom (r i)).Small)
    (ha : Active Γ z (fun i => (a i).val))
include h ha

theorem itemOne :
    Spectral.At Γ (fun i => ((z i).atom (r i)).shortItems (a i)) (fun _ => 1) := by
  apply h.readSlot a ha (fun _ => 1) (fun _ => 1) _ (fun i =>
    ((z i).atom (r i)).smallToken_one (a i))
  apply Word.congr (Scan.Table.identity h.shown.data.degree)
  exact fun i => congrArg (Codec.permutation _).put (map_one (z i).u).symm

theorem itemMul (x y : ∀ i, ((z i).atom (r i)).SlotValue (a i))
    (hx : Spectral.At Γ (fun i => ((z i).atom (r i)).shortItems (a i)) x)
    (hy : Spectral.At Γ (fun i => ((z i).atom (r i)).shortItems (a i)) y) :
    Spectral.At Γ (fun i => ((z i).atom (r i)).shortItems (a i)) (fun i => x i * y i) := by
  let f := fun i => ((z i).atom (r i)).shortPreimage (a i)
  refine h.readSlot a ha _ (fun i => f i (x i) * f i (y i)) ?_ ?_
  · apply Word.congr ((h.preimage a ha x hx).mul (h.preimage a ha y hy) h.shown.data.degree)
    exact fun i => congrArg (Codec.permutation _).put
      (map_mul (z i).u (f i (x i)).val (f i (y i)).val).symm
  exact fun i => ((z i).atom (r i)).smallToken_mul (a i)
    (((z i).atom (r i)).shortPreimage_eq (a i) (x i)) (((z i).atom (r i)).shortPreimage_eq (a i) (y i))

variable (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
include s

theorem sizeSmall :
    Num Γ (fun i => (((z i).atom (r i)).shortEntries (.inl (a i))).length) := by
  have v := (h.transports s a ha).1
  apply (h.items _ v).count.congr
  intro i
  rw [Frame.Chief.AtomRow.shortEntries_small,List.length_map]

theorem oneSmall :
    LocalAt Γ z r (fun i => Sum.inl (a i)) (fun _ => 1) := by
  have v := (h.transports s a ha).1
  exact Spectral.At.congr (LocalAt.toEntry (z := z) (r := r) a (fun _ => 1) (h.itemOne _ v))
    fun _ => map_one _

theorem mulSmall (x y : ∀ i, ((z i).atom (r i)).DataGroup)
    (hx : LocalAt Γ z r (fun i => Sum.inl (a i)) x)
    (hy : LocalAt Γ z r (fun i => Sum.inl (a i)) y) :
    LocalAt Γ z r (fun i => Sum.inl (a i)) (fun i => x i * y i) := by
  let t := fun i => (z i).atom (r i)
  let c := fun i => (t i).component (a i)
  have v := (h.transports s a ha).1
  have b := h.itemMul _ v (fun i => c i (x i)) (fun i => c i (y i))
    (LocalAt.fromEntry a x hx) (LocalAt.fromEntry a y hy)
  apply Spectral.At.congr (LocalAt.toEntry (z := z) (r := r) a _ b)
  exact fun i => (map_mul ((t i).injectAt (a i)) _ _).trans
    (congrArg₂ (· * ·) (LocalAt.reinsert a x hx i) (LocalAt.reinsert a y hy i))

end Parsed

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
