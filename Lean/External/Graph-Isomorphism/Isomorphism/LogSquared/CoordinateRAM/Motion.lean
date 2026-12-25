module

public import Isomorphism.LogSquared.CoordinateRAM.Lines

@[expose] public section

/-! # One comparison at a moving slot suffices to recover the whole row action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

open GI.RAM.First.Quartic.LabelScheme

abbrev matchesAt (z : ChiefJob) (g : z.N.G) (i j : Index z) :=
  Physical.moves z.D z.covers z.main i j g

def MovingVisible : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob),
    ChartData Γ y → Widths Γ y → ∀ (g : ∀ b, (y b).N.G),
    Scan.Table Γ (fun b => (y b).act (g b)) → ∀ (i j : ∀ b, Index (y b)),
    Num Γ (fun b => (i b).val) → Num Γ (fun b => (j b).val) →
    ∀ k : ∀ b, Fin (y b).D.activeRows.length, Num Γ (fun b => (k b).val) →
    Num Γ (fun b => bit (matchesAt (y b) (g b) (i b) (j b)
      ((y b).D.activeRows.get (k b))))

variable (w : Widths Γ y) (g : ∀ b, (y b).N.G)
    (hg : Scan.Table Γ (fun b => (y b).act (g b)))
    (i j : ∀ b, Index (y b))
    (hi : Num Γ (fun b => (i b).val)) (hj : Num Γ (fun b => (j b).val))

include h w hg hi hj

theorem testMotion (test : MovingVisible) :
    Num Γ (fun b => bit (∀ x, matchesAt (y b) (g b) (i b) (j b) x)) := by
  let n := fun b => (y b).D.activeRows.length
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have each := test (Γ := Γ.bindFin n) (fun z => y z.1) (h.pull _ inc) (w.pull _ inc)
    (fun z => g z.1) (Word.weaken hg inc) (fun z => i z.1) (fun z => j z.1)
    (hi.liftFin n) (hj.liftFin n) Sigma.snd (Num.finIndex Γ n)
  let p := fun b => matchesAt (y b) (g b) (i b) (j b)
  apply (bit_forall (q := fun b k => p b ((y b).D.activeRows.get k))
    (layers h).activeLength each).congr
  exact fun b => congrArg bit (propext (listed_all (y b).D.activeRows_spec (p b)))

theorem testImage (test : MovingVisible) :
    Num Γ (fun b => bit ((action (y b)).toPerm (g b) (i b) = j b)) := by
  let f := fun b => (g b)⁻¹
  have inv : Scan.Table Γ (fun b => (y b).act (f b)) :=
    Word.congr (hg.inv h.data.degree) fun b => congrArg (Codec.permutation _).put
      (map_inv (y b).act (g b)).symm
  apply (bit_and (testMotion h w f inv i j hi hj test) (testLines h w f inv i j hi hj)).congr
  exact fun b => congrArg bit (propext
    (Physical.action_test (y b).D (y b).covers (y b).main (i b) (j b) (g b)).symm)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
