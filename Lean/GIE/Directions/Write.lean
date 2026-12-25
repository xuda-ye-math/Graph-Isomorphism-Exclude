module

public import GIE.Directions.Visit
public import GIE.Directions.Planes
public import GIE.Columns.Indices

@[expose] public section

/-! # Charge every table entry by the image direction and its scalar evaluation -/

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

open GIE.Columns GI.RAM.First.Quartic.LabelScheme

theorem Deck.code (d : Deck) (a : Job d.root.N) (g : d.root.N.G) (j : Fin d.size) :
    ((d.perm a g)⁻¹ j).val =
      ((j.modNat.val + (d.form (d.step j.divNat g) (a.f g)).val) % d.root.p) +
        d.root.p * (d.step j.divNat g).val := by
  have h : d.encode (j.divNat,↑j.modNat.val) = j := by
    change finProdFinEquiv (j.divNat,⟨(↑j.modNat.val : ZMod d.root.p).val,_⟩) = j
    have e : (⟨(↑j.modNat.val : ZMod d.root.p).val, ZMod.val_lt _⟩ : Fin d.root.p) =
        j.modNat := Fin.ext ((ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt j.modNat.isLt))
    rw [e]
    exact finProdFinEquiv.apply_symm_apply j
  conv => lhs; arg 1; arg 2; rw [← h]
  rw [d.direct]
  change ((↑j.modNat.val : ZMod d.root.p) + d.form (d.step j.divNat g) (a.f g)).val + d.root.p * (d.step j.divNat g).val = _
  rw [ZMod.val_add,ZMod.val_natCast,Nat.mod_eq_of_lt j.modNat.isLt]

namespace Known

variable {d : α → Deck} (v : Known Γ d)
include v

theorem size : Num Γ (fun i => (d i).size) := v.count.mul v.data.prime

theorem table (a : ∀ i, Job (d i).root.N)
    (g : ∀ i, (d i).root.N.G) (hg : Scan.Table Γ (fun i => (d i).root.act (g i)))
    (hf : Word Γ (fun i => Elimination.row (d i).root.N.coords.tests ((a i).f (g i)))) :
    Scan.Table Γ (fun i => (d i).perm (a i) (g i)) := by
  let n i := (d i).size
  let D := fun z : Σ i, Fin (n i) => d z.1
  let m := fun z : Σ i, Fin (n i) => (D z).count
  have p := v.data.prime.liftFin n
  obtain ⟨l,r⟩ := digits (m := m) (j := Sigma.snd) p (Num.finIndex Γ n)
  have ht := (v.lift n).step (fun z => z.2.divNat) l (fun z => g z.1) (hg.liftFin n)
  have he := (v.lift n).value (fun z => (D z).step z.2.divNat (g z.1)) ht
    (fun z => (a z.1).f (g z.1)) (hf.liftFin n)
  have t : Scan.Table Γ (fun i => ((d i).perm (a i) (g i))⁻¹) := by
    apply Scan.table v.size
    exact ((Radix.mod (r.add he.num) p).add (p.mul ht)).congr fun z =>
      ((d z.1).code _ _ z.2).symm
  exact Word.congr (t.inv v.size) fun i => congrArg (Codec.permutation _).put (inv_inv _)

end Known

end GIE.Directions
