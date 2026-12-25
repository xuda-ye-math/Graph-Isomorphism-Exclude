module

public import Isomorphism.LogSquared.FrameRAM.LocalAllowance
public import Isomorphism.LogSquared.FrameRAM.CoverExit

@[expose] public section

/-! # Access to the passive representation on a coset restriction -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service
variable {r W u : ℕ} {v a : Node} {j : Trail v a}

variable {t : Inventory v.profile r W u}

theorem passiveIn (c : GeneratorCoset v.H) :
    (v.current c).passiveImage ≤ v.passiveImage := by
  change (perm (v.current c).v.q.incl).toPerm.range ≤ (perm v.v.q.incl).toPerm.range
  rw [perm,perm,RightAction.toPerm_ofPerm,RightAction.toPerm_ofPerm]
  rintro _ ⟨g,rfl⟩
  exact ⟨g.val,rfl⟩

def residual (t : Inventory v.profile r W u) (hr : 0 < r) (d : v.LeafCover)
    (x : v.H) : Panel (d.child x) r W u :=
  ⟨t.thin (passiveIn (d.coset x)),hr,d.inj x⟩

theorem projection (y : v.H) : v.passiveMap y = (v.v.q.incl y).2 := by
  rw [Node.passiveMap,Passive.perm,RightAction.toPerm_ofPerm]
  rfl

section
variable {r W u : α → ℕ} {v : α → Node} {l : ∀ i, List (v i).v.P.I}
  {m : ∀ i, (v i).Model} {t : ∀ i, Inventory (v i).profile (r i) (W i) (u i)}

theorem Loaded.value (d : Loaded Γ (v := v) l m t) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) (y : ∀ i, (v (e i)).H)
    (hy : Scan.Table Δ (fun i => (v (e i)).act (y i))) :
    Word Δ (fun i => Codec.nat.list.put
      ((t (e i)).code ((v (e i)).passiveMap.rangeRestrict (y i)))) := by
  have mem := fun i => (show ((v (e i)).v.q.incl (y i)).2 ∈ (v (e i)).passiveImage from
    ⟨y i,projection (y i)⟩)
  apply Word.congr (d.back inc (fun i => (v (e i)).v.q.incl (y i)) mem
    (Word.congr hy fun i => congrArg _ ((m (e i)).agrees (y i)).symm))
  intro i
  exact congrArg (fun g => Codec.nat.list.put ((t (e i)).code g))
    (Subtype.ext (projection (y i)).symm)
end
end Local

end Node

end GI.LogSquared.FrameRAM
end
