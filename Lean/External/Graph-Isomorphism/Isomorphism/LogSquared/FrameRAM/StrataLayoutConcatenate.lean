module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutPassiveMerge

@[expose] public section

/-! # Concatenating the passive listings and their numeric address words -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout

variable {α : Type} {Γ : Formula.Context α} {p r : α → ℕ}
  {s : ∀ i, Rear (p i) (r i)}

theorem rearRead (h : ListRead Γ (fun i => (s i).pool)) : Rear.Read Γ s := by
  refine ⟨h.count.congr (fun _ => List.length_map _),?_⟩
  intro β Δ e inc j hj
  let k := fun i => (Roster.position (s (e i)).sites (j i)).cast
    (List.length_map (s (e i)).atSite).symm
  have w := h.atIndex inc k hj
  apply byTable w
  intro i
  change ((s (e i)).sites.rows.map (s (e i)).atSite).get (k i) = _
  simp only [List.get_eq_getElem,List.getElem_map]
  exact congrArg (s (e i)).atSite (Roster.retrieve _ _)

theorem appendCodes {x y : α → List ℕ}
    (u : Word Γ (fun i => Codec.nat.list.put (x i)))
    (v : Word Γ (fun i => Codec.nat.list.put (y i))) :
    Word Γ (fun i => Codec.nat.list.put (x i ++ y i)) := by
  have f {l : α → List ℕ} (h : Word Γ (fun i => Codec.nat.list.put (l i))) :
      Word Γ (fun i => (l i).flatMap Codec.nat.put) :=
    (h.afterFields (Num.const _ 1)).congr fun _ => Restrict.after_one _ _
  exact ((Roster.count u).add (Roster.count v)).put.append ((f u).append (f v))
    |>.congr fun i => by
      change Codec.nat.put _ ++ _ =
        Codec.nat.put (x i ++ y i).length ++ (x i ++ y i).flatMap Codec.nat.put
      rw [List.length_append,List.flatMap_append]

theorem addressWord {X : α → Type} (l : ∀ i, List (X i)) (f : ∀ i, X i → ℕ)
    (h : Num Γ (fun i => (l i).length))
    (e : Num (Γ.bindFin fun i => (l i).length) (fun z => f z.1 ((l z.1).get z.2))) :
    Word Γ (fun i => Codec.nat.list.put ((l i).map (f i))) := by
  apply (h.put.append (Restrict.map_fields_word (l := l) (f := f) h e)).congr
  intro i
  change Codec.nat.put _ ++ _ =
    Codec.nat.put ((l i).map (f i)).length ++ fields _
  rw [List.length_map]

end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
