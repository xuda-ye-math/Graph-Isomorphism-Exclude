module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Alt
public import GIReduce.Auxiliary.SingleExponential.Forest.Local

@[expose] public section

/-!
# Reading transitions in the fixed transversal

The source and destination transports are read by the unique indices
of their masks. Multiplying three displayed tables gives an element of
the stabilizer, whose induced permutation on child labels is visible.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM.Input

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open First.Quartic.LabelScheme First.Affine.Chart.Letters TreeWire

variable {α : Type} {Γ : Context α} {q : α → Instance}
    {x : ∀ i, Frame Forest.history (q i)} (v : Input Γ x)
    (u : ∀ i, Finset (q i).X) (hu : Cover.Shown Γ (fun i => board (q i)) u)
    (a : ∀ i, Forest.Local.Orbit (x i) (u i))
    (ha : Cover.Shown Γ (fun i => board (q i)) (fun i => (a i).val))

include v hu ha

theorem position : Num Γ (fun i => (Forest.Local.index (x i) (u i) (a i)).val) := by
  let l := fun i => TreeOrder.orbit (x i) (u i)
  let n := fun i => (l i).length
  have h := orbit q u hu x v.budget v.generators
  have eq := Cover.Shown.equal (A := fun z : Σ i, Fin (n i) => board (q z.1))
    (I := fun z => (l z.1).get z.2) (J := fun z => (a z.1).val)
    (Archive.Visible.entries h) (ha.liftFin n)
  refine firstFin (p := fun i j => (l i).get j = (a i).val)
    (Archive.Visible.count h) eq (fun i => Forest.Local.index (x i) (u i) (a i))
    (fun _ => Forest.Local.get_index _ _ _) ?_
  intro i j hj he
  have e := List.get_idxOf (TreeOrder.orbit_nodup (x i) (u i)) j
  change (l i).idxOf ((l i).get j) = j.val at e
  rw [he] at e
  exact hj.ne e.symm

theorem route : Scan.Table Γ (fun i => action (q i)
    (Forest.Local.route (x i) (u i) (a i)).val) :=
  Atom.Probe.get (l := fun i => TreeOrder.transports (x i) (u i))
    (f := fun i => action (q i)) (transports q u hu x v.budget v.generators) v.degree
    (i := fun i => (Forest.Local.index (x i) (u i) (a i)).cast (Forest.Local.length _ _))
    (v.position u hu a ha)

variable (g : ∀ i, (x i).K) (hg : Scan.Table Γ (fun i => action (q i) (g i).val))
include hg

theorem code : Scan.Table Γ (fun i => Forest.Local.code (x i) (u i) (g i) (a i)) := by
  let b := fun i => Forest.Local.target (x i) (u i) (g i) (a i)
  have hb : Cover.Shown Γ (fun i => board (q i)) (fun i => (b i).val) :=
    transport q _ ha (fun i => (g i).val) hg
  have src := v.route u hu a ha
  have dst := v.route u hu b hb
  apply numbered q u x (children q _ u v.forest hu)
    (fun i => Forest.Local.transition (x i) (u i) (g i) (a i))
  apply Word.congr (((dst.inv v.degree).mul hg v.degree).mul src v.degree)
  intro i
  simp only [Forest.Local.transition,Forest.Local.residual,Subgroup.coe_mul,Subgroup.coe_inv,
    map_mul,map_inv,b]

end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM.Input
