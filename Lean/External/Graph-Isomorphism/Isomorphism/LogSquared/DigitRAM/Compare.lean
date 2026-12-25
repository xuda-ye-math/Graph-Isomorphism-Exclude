module

public import Isomorphism.LogSquared.DigitRAM.Written

@[expose] public section

/-! # Returning a complete transporter to the original wreath -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM.Fiber
open GI.Vector.Affine GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Faithful
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Vector.Affine.Frame.Coordinate
open GI.LogSquared.ScalarTable
variable {p d r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (A : Central.Pack N.initial Chief.tablePower r)
    (hs : N.action.Simple) (x : N.VectorPair)
set_option maxRecDepth 3500
set_option maxHeartbeats 700000

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}

open GI.LogSquared.Wide.Change GI.LogSquared.ProjectionRAM
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.QuarticProjection.Inflation.Chief (outer)
open GI.RAM.QuarticProjection.Listed.Anchor (local_table)
open GI.RAM.First.Quartic.LabelScheme
open GI.Quartic.Large.Linear

namespace Trial
variable {t : α → Trial j r} (h : Written Γ t)
include h

theorem Written.readable :
    Base.Readable (Γ := Γ) (fun i => (t i).ask) (fun i => (t i).small) := by
  intro β Δ e inc g hg
  have a := h.site.pull e inc
  exact Principal.mapAt a.data.data (fun i => (t (e i)).s.u.view)
    (fun i => (t (e i)).s.A.val.map) a.size a.map
    (fun i => (t (e i)).s.R.inverse (g i)) (Word.congr hg (fun i =>
      congrArg (Codec.permutation _).put ((t (e i)).s.R.inverse_spec (g i)).symm))

theorem Written.pull {β : Type} {Δ : Formula.Context β} (e : β → α)
    (inc : Inclusion Γ Δ e) : Written Δ (fun i => t (e i)) :=
  ⟨h.site.pull e inc,h.q.weaken inc,h.left.weaken inc,h.right.weaken inc⟩

theorem Written.response (K : Cyclic.Block)
    (b : Word Γ (fun i => Second.answer (t i).ask ((t i).solved K))) :
    Word Γ (fun i => Pullback.reply (t i).act ((t i).restore K)) := by
  have n := h.q.add (h.q.mul h.site.data.data.degree)
  exact GI.LogSquared.Wide.Wire.back_word (fun i => (t i).act) (fun i => (t i).ask.faithful)
    (fun i => (t i).proj) (fun i => (t i).ker) (fun i => (t i).l) n n
    (fun i => (t i).inj) (fun i => (t i).ask.faithful_injective)
    (fun i => (t i).solved K)
    (ProjectionRAM.denominator (t := fun i => (t i).ask) h.packet)
    h.left (h.left.congr fun i => congrArg (fun u => Pullback.coset u (t i).l)
      (t i).encode_eq.symm) b

theorem Written.played (K : Cyclic.Block) :
    Plays Γ (fun i => (t i).log K) (fun i => Pullback.reply (t i).act ((t i).restore K)) := by
  apply (Base.played K (fun i => (t i).ask) (fun i => (t i).small) h.site.size
    h.readable h.packet (fun i => (t i).small_exact)).finish
  intro β e hw
  exact (h.pull (Δ := Γ.reindex e) e ⟨id,fun _ _ => rfl⟩).response K hw

end Trial

end GI.LogSquared.DigitRAM.Fiber
end
