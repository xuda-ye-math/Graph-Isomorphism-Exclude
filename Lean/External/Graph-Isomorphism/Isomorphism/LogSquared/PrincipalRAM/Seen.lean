module

public import Isomorphism.LogSquared.PrincipalRAM.RecoverDelivery

@[expose] public section

/-! # Reading the point of origin in the actual stage -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types
attribute [local instance] Task.typeDecidable Task.typeFintype
open Layers
variable {ι : Type} {d : ι → ℕ} {C : ι → LivePlay.Contracts} {rest : ι → Bits}
    {p : α → LivePlay.Site d C} (h : RawPlay.Read Γ p rest)
    (ha : ∀ i, ¬ (p i).only)
    (v : ∀ i, (p i).q.frame.V) (hv : ∀ i, (p i).q.job.origin = some (v i))
    (row : Word Γ (fun i => GI.RAM.Quartic.Elimination.row (p i).q.frame.coords.tests (v i)))

def start (t : LivePlay.Site d C) (no : ¬ t.only) (w : t.q.frame.V)
    (fixed : t.q.job.origin = some w) : Origin := ⟨source t no,w,fixed⟩

include h row in
theorem seen : Seen Γ (fun i => start (p i) (ha i) (v i) (hv i)) :=
  ⟨fields h ha,row⟩

def atPort (port : Sweep.Port) (u : Layers.Input) := LinearPlay.Linear u.m port u

theorem supplied {t : LivePlay.Site d C} (no : ¬ t.only) (w : t.q.frame.V)
    (fixed : t.q.job.origin = some w) (port : Sweep.Port)
    (eq : atPort port t.v.x t.job w fixed t.a t.s) :
    ∃ D : LinearPlay.Delivery t.job no t.v.x.ht w t.v.x.m port,
      t.a = D.result ∧ t.s = D.trace := by
  obtain ⟨_,D,r⟩ := eq
  exact ⟨D,r⟩

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal
end
