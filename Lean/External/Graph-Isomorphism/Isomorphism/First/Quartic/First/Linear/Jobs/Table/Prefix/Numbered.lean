module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Factor
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Extension
public import Isomorphism.First.Caller.Direct.Labels
public import GIMachine.First.Direct.Coordinate.Number
public import GIMachine.First.Direct.Mask.Majority

@[expose] public section

/-!
# Rendering sparse simple factors on their numbered elements

The order test is performed on a seed in the actual lifted section.
A successful test makes its exact order available. Both copies of
the coordinate action have full active sets.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Direct GI.RAM.First.Direct.Coordinate
open GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Joint
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian (labels)

variable {α : Type} {Γ : Context α} {r : Rates} {a : ℕ} {z : α → Scene r a}

namespace Scene

variable (x : Scene r a) (h : ¬ IsMulCommutative x.factor.U)

abbrev chosen := labels r x.hd x.aut x.y x.factor h
abbrev seed := (x.joint h).seed
abbrev Small := (x.seed h).order ≤ (Scales.mk x.d).P ^ Simple.sparseExponent a 0
abbrev report := Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian.labelWord x.y x.factor h (x.chosen h)

theorem cap (hs : x.Small h) : Nat.card (MulAut (x.seed h).T) ≤ 2 ^ Radical.narrow x.d a := by
  have : Finite x.carrier := Finite.of_injective x.base.action x.base.injective
  apply Radical.LocalCap.narrow_bound x.aut _ ((x.joint h).embeds (x.seed h).split
    (x.seed h).positive)
  exact (x.seed h).exact_order ▸ hs

abbrev numbered (hs : x.Small h) := smallColumn (x.seed h) _ (x.cap h hs)

theorem numbered_eq (hs : x.Small h) : x.chosen h = (x.numbered h hs).labels := by
  unfold chosen labels OrderLocator.locate
  simp only [Section.Seed.identifyOrder,dite_eq_left hs]
  rfl

end Scene

theorem fullMask {n : α → ℕ} (hn : Num Γ n) :
    Word Γ (fun i => List.ofFn (fun j : Fin (n i) => decide (j ∈ Finset.univ))) := by
  apply Mask.bits (p := fun _ j => j ∈ Finset.univ) hn
  apply (Num.const _ 1).congr
  intro i
  exact ((Image.bit_eq _).mpr (Finset.mem_univ _)).symm

theorem sparseWire {d s : α → ℕ} {H : α → Type} [∀ i, Group (H i)]
    {u : ∀ i, Section (d i) (s i) (H i)} {w : ∀ i, (u i).Seed}
    (g : Given Γ u) (t : Seeded Γ u w) (ho : Num Γ (fun i => (w i).order))
    {b : α → ℕ} (bound : ∀ i, Nat.card (MulAut (w i).T) ≤ b i) :
    Word Γ (fun i => wire (u i) (smallColumn (w i) _ (bound i)).labels 0) := by
  let c := fun i => smallColumn (w i) _ (bound i)
  have hm := t.count
  have hn := hm.mul ho
  have act : Coordinate.Action Γ u (fun i => (c i).points) :=
    Coordinate.action (u := u) (w := w) (b := fun i => (w i).order)
      (f := fun i => Coordinate.numbered (w i)) g t ho (readable_numbered g t ho)
      (fun i => (c i).points) (fun i => realizes_numbered (w i) _ (bound i))
  have cols := Coordinate.columns (u := u) g c (extensionColumns g) hn act
  exact render (u := u) (b := fun i => (w i).order) g c 0 hn hm ho
    (fun _ _ => rfl) (fullMask hn) cols

namespace Visible

variable (v : Visible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U)

include v

theorem small : Num Γ (fun i => Image.bit ((z i).Small (h i))) :=
  Coordinate.test a (v.sectionData h) (selected (v.sectionData h))
    (v.toHeader.price (fun i => (z i).hd))

theorem numbered (hs : ∀ i, (z i).Small (h i)) :
    Word Γ (fun i => (z i).report (h i)) := by
  have g := v.sectionData h
  have t := selected g
  have ho := Coordinate.order g t (v.toHeader.price (fun i => (z i).hd)) hs
  apply Word.congr (sparseWire g t ho (fun i => (z i).cap (h i) (hs i)))
  intro i
  rw [Scene.report,Scene.numbered_eq _ _ (hs i)]
  rfl

end Visible
end GI.Quartic.TableRAM.Primitive

