module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Orbit
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Builder

@[expose] public section

/-!
# Comparing a mixed action with the numbered coordinate

A stationary comparison at one small slot per orbit suffices. Large
slots use a comparison on the observations at the actual branch.
All one-dimensional factors are handled without comparing their maps.
-/

noncomputable section

namespace GI.Vector.Coordinates

open Equiv GI.Vector.Source.Atoms GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate

namespace SlotOrbit

variable {F H I S G Z : Type} [Field F] [Group H] [Group G] [Fintype S] [DecidableEq S]
    {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (M : TensorMotion F W H) {π : H →* Perm S} (O : SlotOrbit π) (ι : S → I)
    (hπ : ∀ g x, M.π g (ι x) = ι (π g x))
    (small : I → Prop) [DecidablePred small] (e : Subtype small ≃ S)
    (he : ∀ x : Subtype small, ι (e x) = x.val)
    [Fintype Z] [DecidableEq Z] {Ω : Z → Type}
    [∀ z, DecidableEq (Ω z)] [∀ z, Fintype (Ω z)] (B : ∀ z, Fin 4 → Finset (Ω z))
    (groups : O.Rep → Subgroup G) (q : ∀ j, Fix π (O.embed j) →* groups j)
    (R : ∀ j, Normalized F (groups j) (W (ι (O.embed j))))
    (Q : ∀ x, ¬small x → Normalized F (∀ z, Product (B z)) (W x))
    (J : ∀ z, Subgroup (Perm (Ω z))) (f : H →* Perm Z)
    (u : ∀ z, f.ker →* formal (B z) (J z))
    (hJ : ∀ z, alternatingGroup (Ω z) ≤ J z)

abbrev image := mixedMap B (O.table B groups) J f u hJ (O.shift B groups q)

theorem compare_slots (lines : I → Prop) (g : branch B J f u)
    (line : ∀ x, lines x → lines (M.π g.val x))
    (hr : Stationary M O ι q R)
    (hp : ∀ x (hx : ¬small x), ¬lines x → ∃ c : Fˣ, ∀ v,
      M.move g.val v x = (c : F) • (Q x hx).act (branchProduct B J f u hJ g) (v x)) :
    (tensor M O ι hπ small e he B groups R Q).Matches lines
      (O.image B groups q J f u hJ g) (M.π g.val) (M.lift g.val) := by
  refine ⟨line,moving M O ι hπ small e he B groups q R Q _ (atomAction B J f u hJ) hr g,?_⟩
  intro x hx hl
  obtain ⟨c,hc⟩ := hp x hx hl
  refine ⟨c,fun v => (hc v).trans ?_⟩
  exact congrArg (fun w => (c : F) • w)
    (pinned_actual B (O.table B groups) J f u hJ R small e
      (frames M O ι hπ small e he) Q (O.shift B groups q) g x hx (v x)).symm

end SlotOrbit

namespace Decomposition.Scheme

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    {D : Decomposition (N.actionOver F)} (S : D.Scheme)
    (hk : Fintype.card S.family.I ≤ N.dimension^132)
    (i : Fin (Fintype.card S.family.I))

abbrev numberedMotion : TensorMotion F (S.numberedSlot i) (S.stabilizerOver hk i) :=
  (S.fixed (S.family.numbering i)).comap (S.family.stabilizer S.family.numbering i).toMonoidHom

variable {X G Z : Type} [Group G] [Fintype X] [DecidableEq X]
    {π : S.stabilizerOver hk i →* Perm X} (O : SlotOrbit π) (ι : X → D.X)
    (hπ : ∀ g x, (S.numberedMotion hk i).π g (ι x) = ι (π g x))
    (small : D.X → Prop) [DecidablePred small] (e : Subtype small ≃ X)
    (he : ∀ x : Subtype small, ι (e x) = x.val)
    [Fintype Z] [DecidableEq Z] {Ω : Z → Type}
    [∀ z, DecidableEq (Ω z)] [∀ z, Fintype (Ω z)] (B : ∀ z, Fin 4 → Finset (Ω z))
    (groups : O.Rep → Subgroup G)
    (q : ∀ j, SlotOrbit.Fix π (O.embed j) →* groups j)
    (R : ∀ j, Normalized F (groups j) (S.numberedSlot i (ι (O.embed j))))
    (Q : ∀ x, ¬small x → Normalized F (∀ z, Product (B z)) (S.numberedSlot i x))
    (J : ∀ z, Subgroup (Perm (Ω z))) (f : S.stabilizerOver hk i →* Perm Z)
    (u : ∀ z, f.ker →* formal (B z) (J z))
    (hJ : ∀ z, alternatingGroup (Ω z) ≤ J z)

def orbitChecks (lines : D.X → Prop) [DecidablePred lines]
    (lineChart : ∀ x, lines x → S.numberedSlot i x ≃ₗ[F] F)
    (pinned : ∀ x, lines x → ¬small x)
    (line : ∀ (g : branch B J f u) x, lines x → lines ((S.numberedMotion hk i).π g.val x))
    (hr : SlotOrbit.Stationary (S.numberedMotion hk i) O ι q R)
    (hp : ∀ (g : branch B J f u) x (hx : ¬small x), ¬lines x → ∃ c : Fˣ, ∀ v,
      (S.numberedMotion hk i).move g.val v x =
        (c : F) • (Q x hx).act (branchProduct B J f u hJ g) (v x)) :
    S.checksOver hk i (SlotOrbit.tensor (S.numberedMotion hk i) O ι hπ small e he B groups R Q)
      (branch B J f u) (O.image B groups q J f u hJ) where
  lines := lines
  lineChart := lineChart
  pinned := pinned
  slots g := SlotOrbit.compare_slots (S.numberedMotion hk i) O ι hπ small e he B groups q
    R Q J f u hJ lines g (line g) hr (hp g)

end Decomposition.Scheme
end GI.Vector.Coordinates
