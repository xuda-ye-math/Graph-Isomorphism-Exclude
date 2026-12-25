module

public import Isomorphism.LogSquared.FrameRAM.StrataService

@[expose] public section

/-! # The passive action is a subgroup of the second displayed product -/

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
variable {I J S : Type} {T : I → Type} {U : J → Type}
    [Group S] [∀ j, Group (T j)] [∀ j, Group (U j)]
    (d : RegularOrder U Unit) (a : RegularOrder T (Fin d.degree))
    (u : S →* Full T (Fin d.degree)) (v : S →* Full U Unit)

abbrev host (d : RegularOrder U Unit) (T : I → Type) [∀ i, Group (T i)] :=
  (⊤ : Subgroup (∀ i, T i)).prod d.action.range

def decode (hs : ∀ x, u x ∈ host d T) : S →* Full U Unit :=
  let e := MulEquiv.ofBijective d.action.rangeRestrict
    ⟨fun _ _ h => d.faithful (congrArg Subtype.val h),d.action.rangeRestrict_surjective⟩
  e.symm.toMonoidHom.comp
    (((MonoidHom.snd _ _).comp u).codRestrict d.action.range (fun x => (hs x).2))

theorem sync_decode (hs : ∀ x, u x ∈ host d T) (x : S) :
    (u x).2 = d.action (decode d u hs x) := by
  let e := MulEquiv.ofBijective d.action.rangeRestrict
    ⟨fun _ _ h => d.faithful (congrArg Subtype.val h),d.action.rangeRestrict_surjective⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨(u x).2,(hs x).2⟩).symm

structure Stacked where
  p : ℕ
  [prime : Fact p.Prime]
  J : Type
  U : J → Type
  [group : ∀ j, Group (U j)]
  [finite : ∀ j, Fintype (U j)]
  [eqU : ∀ j, DecidableEq (U j)]
  back : RegularOrder U Unit
  z : Limits
  job : Instance p (Fin back.degree) z
  bases : Bases job
  front : RegularOrder job.P.T (Fin back.degree)
  sorted : ∀ y, Roster.rank front.tail y = y.val
  compatible : ∀ g, (job.q.incl g).2 ∈ back.action.range

attribute [instance] Stacked.prime Stacked.group Stacked.finite Stacked.eqU

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
