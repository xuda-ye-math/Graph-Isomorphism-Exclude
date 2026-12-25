module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutMove
public import GITheory.Bound.Layers.Orbit

@[expose] public section

/-! # Enumerate the short-row orbit without computing a binomial sum -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

structure CutRow where
  a : PointBoard
  r : ℕ
  slots : Fintype.card a.X ≤ a.u
  k : a.ShortRow r

namespace CutRow
variable (b : CutRow)

abbrev act := b.a.rowAction b.r
abbrev f := b.a.stabilizerAction
abbrev s := b.a.initialList b.slots
abbrev stab := b.act.stabilizer b.k
abbrev u := b.f.comp b.stab.subtype
abbrev reach := Sift.orbitReps b.act b.k b.s
abbrev stable := stabRows b.s b.act b.k

theorem generated : listGroup b.s = ⊤ := by
  let _ := b.a.upper_finite
  exact initial_generated b.a.D b.a.upper.subtype b.a.sources b.a.sources_top b.slots

theorem reach_bound : b.reach.length ≤ 2 ^ Fintype.card b.a.LightSite := by
  refine (Sift.orbitReps_length _ _ _).trans ((Fintype.card_subtype_le _).trans ?_)
  rw [Fintype.card_finset]

theorem stable_image : b.stable.map b.u = (Sift.stabilizerList b.act b.k b.s).map b.f := by
  unfold stable stabRows
  rw [List.map_pmap]
  exact List.pmap_eq_map (f := ⇑b.f) _

structure Display (Γ : Formula.Context α) (b : α → CutRow) : Prop where
  names : Names Γ (fun i => (b i).a)
  power : Num Γ (fun i => 2 ^ Fintype.card (b i).a.LightSite)
  gens : PermList Γ (fun i => (b i).s.map (b i).f)
  mask : LightMask Γ (fun i => (b i).a) (fun i => (b i).k.val)

namespace Display
variable {b : α → CutRow} (h : Display Γ b)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α}
    (j : Inclusion Γ Δ e) : Display Δ (b ∘ e) :=
  ⟨h.names.pull j,h.power.weaken j,Word.pull h.gens e j.port j.value,
    h.mask.pull e j.port j.value⟩

theorem orbit : PermList Γ (fun i => (b i).reach.map (b i).f) := by
  have eq := fun i => Sift.stages_eq_orbitReps (b i).act (b i).k (b i).s (b i).reach_bound
  apply Word.congr (Seed.stages (fun i => (b i).act) (fun i => (b i).k)
    (fun i => (b i).f) (fun i => (b i).s) h.names.total h.power h.gens
    (fun i => by rw [eq i]; exact (b i).reach_bound)
    (h.names.matchRows (fun i => (b i).k) h.mask))
  exact fun i => congrArg (Codec.permutation _).list.put (congrArg (List.map (b i).f) (eq i))

theorem stabilizers : PermList Γ (fun i => (b i).stable.map (b i).u) := by
  have w := Schreier.list (ρ := fun i => (b i).act)
    (x := fun i => (b i).k) (f := fun i => (b i).f)
    (h.names.matchRows (fun i => (b i).k) h.mask) h.names.total
    (fun i => (b i).reach) h.orbit (fun i => (b i).s) h.gens
  exact Word.congr w fun i => congrArg (Codec.permutation _).list.put (b i).stable_image.symm

end Display
end CutRow

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
