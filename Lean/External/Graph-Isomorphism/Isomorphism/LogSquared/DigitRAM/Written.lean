module

public import Isomorphism.LogSquared.DigitRAM.Decode
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Rebase.HintRows

@[expose] public section

/-! # Writing both cosets and the cyclic cover in the same order -/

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
structure Written (Γ : Formula.Context α) (t : α → Trial j r) : Prop where
  site : Site.Shown Γ (fun i => (t i).s)
  q : Num Γ (fun i => (t i).q)
  left : Word Γ (fun i => Pullback.coset (t i).act (t i).l)
  right : Word Γ (fun i => Pullback.coset (t i).act (t i).z)

open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase (hintList)
variable {t : α → Trial j r} (h : Written Γ t)
include h

theorem Written.rels :
    PermList Γ (fun i => (t i).ask.J.cover.relations.map (t i).ask.J.cover.group.subtype) :=
  hintList (fun i => (t i).s.R) (fun i => (t i).s.H.relations)
    h.site.data.data.degree h.site.relations

theorem Written.enlarge (c : ∀ i, GeneratorCoset (Wreath (t i).s.u.M.G (Fin (t i).q)))
    (hw : Word Γ (fun i => Pullback.coset (t i).act (c i))) :
    ShortRead.Rows Γ (fun i => Faithful.Packet.rows (send (t i).proj (t i).ker (c i))) := by
  let a := fun i => (t i).ask
  let z := fun i => (c i).project (t i).proj
  let l := fun i => (a i).J.cover.relations
  let A := fun i => (a i).J.cover.group
  have hd := h.site.data.data.degree
  have r := Decode.rows a hd h.q z (hw.congr fun i => by
    rw [← (t i).encode_eq]
    exact GI.LogSquared.Wide.Wire.projected_coset (a i).faithful (t i).proj (c i))
  have d := QuarticProjection.Wide.denominator (A := A) (l := l) hd h.q h.rels
  have p := QuarticProjection.Wide.enlarged (A := A) (l := l) (z := z) h.q h.rels r d
  exact (ShortRead.readRows (r := fun i => Faithful.Packet.rows (send (t i).proj (t i).ker (c i)))
    (tail := fun _ => []) hd h.q (p.congr fun i => (List.append_nil _).symm)).1

theorem Written.packet : ShortRead.Packet Γ (fun i => (t i).ask.packet) :=
  ⟨h.site.data.data.degree,h.q,
    hintList (fun i => (t i).s.R) (fun i => (t i).s.R.gens) h.site.data.data.degree
      h.site.data.data.perms,
    h.rels,hintList (fun i => (t i).s.R) (fun i => (t i).s.H.lifts)
      h.site.data.data.degree h.site.invisible,
    h.enlarge (fun i => (t i).l) h.left,h.enlarge (fun i => (t i).z) h.right⟩

end Trial

end GI.LogSquared.DigitRAM.Fiber
end
