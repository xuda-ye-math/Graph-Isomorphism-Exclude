module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreCodes

@[expose] public section

/-! # Use one heavy alphabet for every trial subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq
attribute [local instance] vectorEq heavyVectors formEq forms
variable {x : α → PointBoard}
    (z : ∀ i, GeneratorCoset (x i).fixedGroup)
    (v : ∀ i, (globalHeavy (x i).D).Vectors → Bits)
    (f : ∀ i, (globalHeavy (x i).D).Forms → Bits)
    (r : α → ℕ)

abbrev shared (a : PointBoard) := roster a.D (Main a.D).subtype (main_names a.D)
abbrev scheduleFrames (a : PointBoard) (r : ℕ) := (shared a).frames (4*r)

structure Display (Γ : Formula.Context α) : Prop where
  vectors : Archive.Visible Γ v (fun i => (shared (x i)).vectors)
  forms : Archive.Visible Γ f (fun i => (shared (x i)).forms)
  vector : VectorAccess v Γ
  form : FormAccess f Γ
  pair : ReadsPairing (fun i => globalHeavy (x i).D) v f Γ
  count : Num Γ (fun i => (scheduleFrames (x i) (r i)).length)
  read : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (scheduleFrames (x (e i)) (r (e i))).length,
      Num Δ (fun i => (j i).val) →
      ShownFrame (fun i => globalHeavy (x (e i)).D) (fun i => v (e i)) (fun i => f (e i))
        (fun i => (scheduleFrames (x (e i)) (r (e i))).get (j i)) Δ

variable {v f r}

theorem Display.trial [∀ i, Fintype (x i).I] (u : Display v f r Γ) (d : Names Γ x)
    (U : Word Γ (fun i => Codec.nat.list.put ((x i).positions.map (anchorRank (x i)))))
    (hz : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (z i)))
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (I : ∀ i, Finset (x (e i)).LightSite) (s : LightMask Δ (fun i => x (e i)) I)
    (j : ∀ i, Fin (frames (x (e i)) (z (e i)) (r (e i))).length)
    (hj : Num Δ (fun i => (j i).val)) :
    PermList Δ (fun i => (byRoster (x (e i)) (z (e i))
      (I i,(frames (x (e i)) (z (e i)) (r (e i))).get (j i))).map (perm z (e i))) := by
  apply byRosterRead (fun i => z (e i)) (fun i => v (e i)) (fun i => f (e i))
    (d.pull inc) (U.weaken inc) (hz.weaken inc) s
    (fun i => (frames (x (e i)) (z (e i)) (r (e i))).get (j i))
    (u.vectors.pull e inc.port inc.value) (u.forms.pull e inc.port inc.value)
  · intro γ Λ k h
    exact u.pair (e := e ∘ k) ⟨h.port ∘ inc.port,
      fun p i => (h.value _ _).trans (inc.value p (k i))⟩
  · intro γ Λ k h
    exact vectorMatches z v d.toLengths u.vector (e := e ∘ k) ⟨h.port ∘ inc.port,
      fun p i => (h.value _ _).trans (inc.value p (k i))⟩
  · intro γ Λ k h
    exact formMatches z f d.toLengths u.form (e := e ∘ k) ⟨h.port ∘ inc.port,
      fun p i => (h.value _ _).trans (inc.value p (k i))⟩
  exact u.read inc j hj

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
