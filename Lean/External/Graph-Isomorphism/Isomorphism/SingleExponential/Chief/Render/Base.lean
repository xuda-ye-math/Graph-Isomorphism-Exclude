module

public import Isomorphism.SingleExponential.Chief.Render.Small
public import Isomorphism.First.Enumeration.Mixed.Atoms.Transition

@[expose] public section

/-!
# Computing local multipliers by transporting along an orbit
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
    (u : ∀ i, ((z i).atom (r i)).subgroup)
    (hu : Scan.Table Γ (fun i => (z i).rowAct (r i) (u i).val))
    (a : ∀ i, ((z i).atom (r i)).Small) (ha : Active Γ z (fun i => (a i).val))
include h hu ha

theorem previousActive :
    Active Γ z (fun i => (((z i).atom (r i)).previousSlot (u i) (a i)).val) := by
  have v : Scan.Table Γ (fun i => (z i).u (u i).val.val⁻¹) := by
    apply Word.congr (hu.inv h.shown.data.degree)
    exact fun i => congrArg (Codec.permutation _).put (map_inv (z i).u _).symm
  have k := h.shown.layers.activePerm _ ha (fun i => (u i).val.val⁻¹) v
  apply Spectral.At.congr k
  intro i
  rw [map_inv]
  rfl

include s

theorem loopWord : Scan.Table Γ (fun i => (z i).u
    (((z i).atom (r i)).orbitWord (u i) (a i)).val) := by
  let t := fun i => (z i).atom (r i)
  let b := fun i => (t i).split.moving (u i).val (a i)
  have hb := h.shown.layers.activePerm _ ha (fun i => (u i).val.val) hu
  have l := (h.transports s a ha).2
  have k := (h.transports s b hb).2
  have n := h.shown.data.degree
  apply Word.congr ((k.mul hu n).mul (l.inv n) n)
  intro i
  dsimp only
  rw [Frame.Chief.AtomRow.orbitWord_value]
  change _ = (Codec.permutation _).put ((z i).rowAct (r i)
    ((t i).orbit.transport (b i) * (u i).val * ((t i).orbit.transport (a i))⁻¹))
  rw [map_mul,map_mul,map_inv]

theorem multiplierEntry :
    LocalAt Γ z r (fun i => Sum.inl (a i))
      (fun i => ((z i).atom (r i)).multiplier (u i) (a i)) := by
  let t := fun i => (z i).atom (r i)
  let b := fun i => (t i).representative (a i)
  let l := fun i => (t i).localLoop (u i) (a i)
  have hb := (h.transports s a ha).1
  exact LocalAt.toEntry (z := z) (r := r) a (fun i => ((t i).smallGroup (b i)).read (l i))
    (h.readSlot b hb _ (fun i => (t i).orbitWord (u i) (a i)) (h.loopWord s u hu a ha)
      (fun i => (t i).smallToken_read (b i) (l i)))

theorem baseSmall :
    LocalAt Γ z r (fun i => Sum.inl (a i))
      (fun i => ((z i).atom (r i)).baseValue (u i) (.inl (a i))) := by
  let b := fun i => ((z i).atom (r i)).previousSlot (u i) (a i)
  have k := h.multiplierEntry s u hu b (h.previousActive u hu a ha)
  exact LocalAt.transfer (b := fun i => Sum.inl (a i)) k
    (fun i => ((z i).atom (r i)).previous_color (u i) (a i))

end Parsed

private theorem casesValue {X Y : α → Type} {P : α → Prop}
    (l : ∀ i, X i → List (Y i)) (f : ∀ i, X i → Y i) (a : ∀ i, X i)
    (hp : Num Γ (fun i => bit (P i)))
    {b : ∀ i : Subtype P, X i.val} {c : ∀ i : {i // ¬ P i}, X i.val}
    (eb : (fun i : Subtype P => a i.val) = b)
    (ec : (fun i : {i // ¬ P i} => a i.val) = c)
    (yes : Spectral.At (Γ.reindex (@Subtype.val α P))
      (fun i => l i.val (b i)) (fun i => f i.val (b i)))
    (no : Spectral.At (Γ.reindex (@Subtype.val α (fun i => ¬ P i)))
      (fun i => l i.val (c i)) (fun i => f i.val (c i))) :
    Spectral.At Γ (fun i => l i (a i)) (fun i => f i (a i)) := by
  subst b c
  exact casesAt hp yes no

namespace Parsed

variable (h : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (u : ∀ i, ((z i).atom (r i)).subgroup)
    (hu : Scan.Table Γ (fun i => (z i).rowAct (r i) (u i).val))

private theorem baseLetter {P : α → Prop}
    (j : ∀ i : Subtype P, ((z i.val).atom (r i.val)).Big)
    (t : ∀ i : Subtype P, RetainedLetters (((z i.val).atom (r i.val)).labels (j i))) :
    LocalAt (Γ.reindex (@Subtype.val α P)) (fun i => z i.val) (fun i => r i.val)
      (fun i => ((z i.val).atom (r i.val)).letter (j i) (t i))
      (fun i => ((z i.val).atom (r i.val)).baseValue (u i.val)
        (((z i.val).atom (r i.val)).letter (j i) (t i))) := by
  apply LocalTable.unit
  exact LocalTable.identity (fun i => ((z i.val).atom (r i.val)).shortEntries_large
    ⟨⟨j i,(t i).1⟩,(t i).2⟩)

attribute [local irreducible] Frame.Chief.AtomRow.baseValue

include h s hu

private theorem baseLeft {P : α → Prop}
    (b : ∀ i : Subtype P, ((z i.val).atom (r i.val)).Small)
    (hb : Active (Γ.reindex (@Subtype.val α P)) (fun i => z i.val) (fun i => (b i).val)) :
    LocalAt (Γ.reindex (@Subtype.val α P)) (fun i => z i.val) (fun i => r i.val)
      (fun i => Sum.inl (b i))
      (fun i => ((z i.val).atom (r i.val)).baseValue (u i.val) (.inl (b i))) :=
  (h.reindex (@Subtype.val α P)).baseSmall (s.reindex (@Subtype.val α P))
    (fun i => u i.val) (hu.reindex (@Subtype.val α P)) b hb

theorem baseAt (a : ∀ i, ((z i).atom (r i)).Address) (ha : Sites Γ z r a) :
    LocalAt Γ z r a (fun i => ((z i).atom (r i)).baseValue (u i) (a i)) := by
  obtain ⟨P,hp,⟨b,hb,eb⟩,⟨j,t,_,_,et⟩⟩ := h.splitSites a ha
  exact casesValue (fun i => ((z i).atom (r i)).shortEntries)
    (fun i => ((z i).atom (r i)).baseValue (u i)) a hp eb et
    (h.baseLeft s u hu b hb) (baseLetter (Γ := Γ) (z := z) (r := r) u j t)

end Parsed

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
