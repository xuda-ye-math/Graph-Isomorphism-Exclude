module

public import Isomorphism.LogSquared.InnerRAM.Assemble

@[expose] public section

/-! # Recovering the generator tables and one lift of each generator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.InnerRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



def queryGen : General.Selector where
  accept _ _ s _ k y := ∃ i : Fin s.length, i.val = k ∧ s.get i = y
  compute v _ s _ k y h n l d := by
    choose i e f using h
    have t := Probe.get (l := s) (f := fun a => (v a).act) l n
      (i := i) (d.congr fun a => (e a).symm)
    apply Word.congr t
    intro a
    exact congrArg (fun g => (Codec.permutation (v a).n).put ((v a).act g)) (f a)

variable {α : Type} {Γ : Context α} {n : α → ℕ} {u : ∀ i, Cover (Fin (n i))}
    [∀ i, Nontrivial (u i).denote] (h : Explicit.Wire.Given Γ u)

include h

theorem chart :
    Num Γ (fun i => (w (u i)).n) ∧
    PermList Γ (fun i => (E (u i)).gens.map (w (u i)).act) :=
  readNat (words h)

theorem lifts :
    PermList Γ (fun i => (E (u i)).gens.map
      (fun g => (v (u i)).act ((E (u i)).lift g))) := by
  let k := fun i => (E (u i)).gens.length
  have n : Num Γ k := Probe.count (l := fun i => (E (u i)).gens)
    (f := fun i => (w (u i)).act) (chart h).2
  apply Probe.mapTables (l := fun i => (E (u i)).gens)
    (fun i g => (v (u i)).act ((E (u i)).lift g)) n
  exact select (expand h k) queryGen _ (Num.finIndex Γ k)
    (fun b => (E (u b.1)).gens.get b.2) (fun b => ⟨b.2,rfl,rfl⟩)

end GI.LogSquared.InnerRAM
end
