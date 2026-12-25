module

public import Isomorphism.LogSquared.TowerRAM.Returned

@[expose] public section

/-! # Replaying a marked orbit comparison in every readable subcontext -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.First.Quartic.Inflation GI.LogSquared.Feedback
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.LogSquared.Affine.Raw (Item)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open RecoveryPlay
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open GI.Quartic.Large.Linear
open GI.LogSquared.Affine (Marker)
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect (Source Fields)

structure Reading (Γ : Formula.Context α) (p : α → Sweep.Port)
    (u : α → ShortPerfect.Source) : Prop where
  supply : Desk Γ p
  fields : ShortPerfect.Fields Γ u
  eq : ∀ i, (p i).d = (u i).s.x.d

namespace Reading
variable {p : α → Sweep.Port} {u : α → ShortPerfect.Source} (k : Reading Γ p u)
include k

theorem degree : Num Γ (fun i => (u i).s.x.d) :=
  k.supply.degree.congr k.eq

theorem scale : Num Γ (fun i => (Scales.mk (u i).s.x.d).P) :=
  k.supply.scale.congr (fun i => congrArg (fun d => (Scales.mk d).P) (k.eq i))

theorem pull {β : Type} {Δ : Formula.Context β} (f : β → α) (inc : Inclusion Γ Δ f) :
    Reading Δ (fun i => p (f i)) (fun i => u (f i)) :=
  ⟨k.supply.pull f inc,k.fields.pull f inc.port inc.value,fun i => k.eq (f i)⟩

theorem cell (render : Renders) (main : GI.CFSG) (e : ℕ)
    (a b : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val))
    {s : α → Script} {v : ∀ i, (u i).N.Raw}
    (ok : ∀ i, Returned main e (p i) (u i) (a i) (b i) (s i) (v i)) :
    Plays Γ s (fun i => Solvable.reply (Jobs.cover (u i).N) (v i)) := by
  choose r eq hr using ok
  have hw := (k.fields.frame main k.scale k.degree a b ha hb).write
  have run := k.supply.play render main .cell e hw hr
  apply run.finish
  intro β f h
  have q := k.pull (Δ := Γ.reindex f) f ⟨id,fun _ _ => rfl⟩
  exact (q.fields.entry main q.scale q.degree (fun i => a (f i)) (fun i => b (f i))
    (ha.reindex f) (hb.reindex f) (fun i => r (f i)) h).congr
    (fun i => congrArg (Solvable.reply (Jobs.cover (u (f i)).N)) (eq (f i)).symm)

end Reading

end GI.LogSquared.Wide.Wire.TowerPlay
end
