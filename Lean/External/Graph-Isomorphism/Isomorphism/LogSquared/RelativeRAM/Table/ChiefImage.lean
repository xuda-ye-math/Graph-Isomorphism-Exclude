module

public import Isomorphism.LogSquared.LocalRAM.ChiefPulled
public import Isomorphism.LogSquared.RelativeRAM.Table.Cases

@[expose] public section

/-! # Primitive-image chief series from the visible action and the ambient capacity -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open TablesRun.Refinement Factors.FirstLayer GI.ChiefStep
variable {α : Type} {Γ : Formula.Context α} {p : α → Problem}

namespace Problem
variable (u : Problem)

local instance (t : Problem) : Finite t.view.G :=
  inferInstanceAs (Finite t.ρ.toPerm.range)

theorem image_limit (main : GI.CFSG) :
    abelianOrder u.view.G ≤ u.x.X.N ^ massPower := by
  have h := u.hp.range.abelian_product (points u.ρ).faithful main.outer_order.degree
  rw [Nat.card_fin] at h
  exact h.trans (Nat.pow_le_pow_left u.hn _)

theorem image_code :
    tape u.view.act (BuildChain.build u.view.D u.search.gens u.search.generates).chain =
      tape u.ρ.toPerm.range.subtype (Series.image u.x.D u.ρ).chain := by
  have h : u.view.act = u.ρ.toPerm.range.subtype := MonoidHom.ext u.action
  rw [h]
  exact (tape_cast u.ρ.toPerm.range.subtype (Fintype.card_fin u.n)
    (BuildChain.build u.view.D u.search.gens u.search.generates)).symm

end Problem

theorem Known.chief (k : Known Γ p) (main : GI.CFSG) :
    Word Γ (fun i => tape (p i).ρ.toPerm.range.subtype (Series.image (p i).x.D (p i).ρ).chain) := by
  let : ∀ i, Finite (p i).view.G := fun i =>
    inferInstanceAs (Finite (p i).ρ.toPerm.range)
  have out := build_word (Γ := Γ) (fun i => (p i).view) (fun i => (p i).search.gens)
    (fun i => (p i).search.generates) k.rows k.search
    (Cap.fixed_power k.capacity massPower) (fun i => (p i).image_limit main)
  exact out.congr fun i => (p i).image_code

end GI.LogSquared.Wide.Wire.RelativeRun
end
