module

public import Isomorphism.LogSquared.MarkedRAM.Roster
public import Isomorphism.First.Quartic.Ordinary.RowRecover.Select

@[expose] public section

/-!
# Reading a synchronized choice from one restored entry

The mathematical recovery first looks for a representative with
the requested top. It then corrects the top using two canonical
lifts, even when the supplied coset is empty. Both operations use
the displayed ordered generators of the leaf group.
-/

noncomputable section

set_option autoImplicit false

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.MarkedChart

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.LogSquared.Wide

open GI.Abelian.Types

namespace Source

variable (u : Source)

abbrev Top := u.top.range

abbrev recovery :=
  GI.Vector.Affine.Job.Seed.orbitRecovery u.s.gamma u.π u.Top.subtype u.Top.subtype_injective

abbrev liftTop (q : u.Top) := u.task.liftTop u.s.x.F q

theorem select_eq (e : u.N.Raw) (q : u.Top) :
    let g := u.recovery.pick e q
    Jobs.cover u.N (u.recovery.select e q) =
      Jobs.cover u.N g * (Jobs.cover u.N (u.liftTop (u.π.π g)))⁻¹ *
        Jobs.cover u.N (u.liftTop q) := by
  dsimp only [Projection.Recovery.select]
  rw [map_mul,map_mul,map_inv]
  rfl

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (q : ∀ i, (u i).Top)
    (hq : Scan.Table Γ (fun i => (u i).projected.action (q i)))

include hq

theorem liftTop : Scan.Table Γ (fun i => Jobs.cover (u i).N ((u i).liftTop (q i))) :=
  Affine.TopOnly.pick h.seen.basic.leaf (fun i => (u i).s.view) (fun i => (u i).top)
    h.seen.basic.degree h.seen.basic.top (fun i => (q i).val) hq

variable (e : ∀ i, (u i).N.Raw)
    (he : Word Γ (fun i => Solvable.reply (Jobs.cover (u i).N) (e i)))

include he

theorem pickTop :
    Scan.Table Γ (fun i => Jobs.cover (u i).N ((u i).recovery.pick (e i) (q i))) := by
  let v := fun i => Jobs.cover (u i).N
  let l := fun i => Solvable.generators (e i)
  let g := fun i => Solvable.representative (e i)
  obtain ⟨hl,hg⟩ := Solvable.parts v e h.seen.seed.degree he
  have hw := ShortRead.Pullback.representative v (fun i => (u i).projected.action)
    (fun i => (u i).ambient.injective) (fun i => (u i).projected.injective)
    (fun i => (u i).top.rangeRestrict) l h.seen.seed.degree h.seen.basic.degree hl
    (h.seen.quotientColumn.transfer l hl) g q hg (h.seen.quotientColumn.element g hg) hq
  apply Word.congr (he.iteTop hw (Scan.Table.identity h.seen.seed.degree))
  intro i
  dsimp only [l,g]
  cases e i with
  | none => simp only [Projection.Recovery.pick,map_one]; rfl
  | some x => rfl

theorem selectTop :
    Scan.Table Γ (fun i => Jobs.cover (u i).N ((u i).recovery.select (e i) (q i))) := by
  let g := fun i => (u i).recovery.pick (e i) (q i)
  have first := h.pickTop q hq e he
  have lift := h.liftTop (fun i => (u i).π.π (g i)) (h.seen.quotientColumn.element g first)
  apply Word.congr ((first.mul (lift.inv h.seen.seed.degree) h.seen.seed.degree).mul
    (h.liftTop q hq) h.seen.seed.degree)
  exact fun i => congrArg (Codec.permutation _).put ((u i).select_eq (e i) (q i)).symm

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.MarkedChart
end
