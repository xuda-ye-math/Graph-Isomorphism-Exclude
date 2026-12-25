module

public import GIReduce.Vector.Recursion.Program

@[expose] public section

/-!
# The independent product on the parent position domain

The two factors have disjoint supports. Multiplication in the ambient
group gives a faithful embedding, so even a product intersection can
be run by the same position equalizer without enlarging the domain.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector

open GI.Tables GI.Selection GI.Primitive

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

open Coupling

variable (i : z.p.Index)

abbrev sectionGroup := z.N.D.batchGroup (z.N.A.batch (z.p.atRow i))
  (z.N.D.orbitSpan (z.N.A.complement (z.p.atRow i)) z.N.x)

abbrev groupPair := z.sectionGroup i × z.N.A.retainedGroup z.N.η z.p i

def joined : z.groupPair i →* z.N.A.ambient :=
  product (z.sectionGroup i).subtype
    ((z.N.A.complement (z.p.atRow i)).subtype.comp (z.N.A.projection z.N.η z.p i))
    (fun g v => z.N.A.batch_commute _ ⟨g.val,g.property.1⟩ v.val)

theorem joined_inj : Function.Injective (z.joined i) := by
  intro a b he
  have h := z.N.A.unique (z.p.atRow i) (v := a.2.val) (u := b.2.val)
    (m := ⟨a.1.val,a.1.property.1⟩) (n := ⟨b.1.val,b.1.property.1⟩) he
  have ha := congrArg Subtype.val h.2
  exact Prod.ext (Subtype.ext ha) (Subtype.ext h.1)

def pairDomain := z.N.R.domain.restrict (z.joined i) (z.joined_inj i)

variable [Fintype P] [DecidableEq P] [DecidableEq G]

def solvePair (q : Pair (z.groupPair i)) : q.Reply :=
  let := z.N.A.ambientEq
  Equalizer.solve (z.pairDomain i) z.N.R.positionsDomain q
    (z.N.A.ambient.subtype_injective.comp (z.joined_inj i))

theorem solvePair_visits (q : Pair (z.groupPair i)) :
    let := z.N.A.ambientEq
    (Equalizer.run (z.pairDomain i) z.N.R.positionsDomain q).visits ≤ 2^(6*z.N.degree) :=
  let := z.N.A.ambientEq
  Equalizer.visits _ _ _

end State
end GI.Position.Batches.Mixed.Vector
