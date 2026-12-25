module

public import GIE.Directions.Deck
public import GIE.Backend.Second

@[expose] public section

/-! # Listing the directions and computing the induced permutations -/

noncomputable section
namespace GIE.Directions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical

open scoped Root
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine GI.RAM.First.Labels
open GI.LogSquared GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.LogSquared.Coordinates.Native
open GIE.Positions
variable {α : Type} {Γ : Context α} {x : α → Root}

open GI.RAM.First.Affine.Chart GIE.Machine

structure Known (Γ : Context α) (d : α → Deck) : Prop where
  root : Word Γ (fun i => (d i).root.packet)
  cap : Num Γ (fun i => (d i).cap)

namespace Known

variable {d : α → Deck} (v : Known Γ d)
include v

theorem data : GI.RAM.First.Quartic.Inflation.Affine.Data Γ (fun i => (d i).root.act)
    (fun i => Principal.zeroJob (d i).root.N) := source (x := fun i => (d i).root) v.root

theorem lift (n : α → ℕ) : Known (Γ.bindFin n) (fun z => d z.1) :=
  ⟨v.root.liftFin n,v.cap.liftFin n⟩

theorem representatives :
    PermList Γ (fun i => (d i).reps.map (d i).root.act) := by
  apply Seed.stages (fun i => dual (d i).root) (fun i => seed (d i).root)
    (fun i => (d i).root.act) (fun i => (d i).root.N.gens) v.data.degree v.cap v.data.perms
    (fun i => (d i).short)
  intro β Δ a r h g t hg ht
  exact equal (x := fun j => (d (a j)).root) (v.root.pull a r h) g t hg ht

theorem count : Num Γ (fun i => (d i).count) :=
  v.representatives.count.congr fun _ => List.length_map _

theorem get (j : ∀ i, (d i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (d i).root.act ((d i).r (j i))) := by
  have t := v.representatives.get v.data.degree
    (i := fun z => Fin.cast (List.length_map ((d z).root.act)).symm (j z)) hj
  exact Word.congr t fun i => by
    simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]

theorem step (j : ∀ i, (d i).Index) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, (d i).root.N.G) (hg : Scan.Table Γ (fun i => (d i).root.act (g i))) :
    Num Γ (fun i => ((d i).step (j i) (g i)).val) := by
  let n i := (d i).count
  let t i := (d i).r (j i) * g i
  have ht : Scan.Table Γ (fun i => (d i).root.act (t i)) := by
    apply Word.congr ((v.get j hj).mul hg v.data.degree)
    intro i
    exact congrArg (Codec.permutation _).put (map_mul (d i).root.act _ _).symm
  have read := (v.lift n).get Sigma.snd (Num.finIndex Γ n)
  have m := equal (x := fun z : Σ i, Fin (n i) => (d z.1).root) (v.root.liftFin n)
    (fun z => (d z.1).r z.2) (fun z => t z.1) read (ht.liftFin n)
  exact first_num (m := n) (Q := fun i k => (d i).form k = atPoint (d i).root (t i))
    (fun i => (d i).covers (t i)) v.count m

theorem value (j : ∀ i, (d i).Index) (hj : Num Γ (fun i => (j i).val))
    (w : ∀ i, (d i).root.N.V)
    (hw : Word Γ (fun i => Elimination.row (d i).root.N.coords.tests (w i))) :
    Coeff Γ (fun i => (d i).form (j i) (w i)) :=
  moved (x := fun i => (d i).root) v.root _ (v.get j hj) w hw

end Known

end GIE.Directions
