module

public import GIReduce.Position.Batches.Mixed.Domain
public import GIReduce.Position.Batches.Mixed.Compress
public import GIReduce.Position.Budget.PureGenerators

@[expose] public section

/-!
# Recognizing trivial local maps from the numbered anchors

The regular local domains keep a distinguished identity point at every
position. Their action reads the local map even when the position moves.
Restriction to a retained layout keeps precisely this invariant.
-/

namespace GI.Position.Batches.Mixed

variable {G X L P : Type} {ι : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group L] {A : Layout G X ι} {η : L →* A.ambient} {t : ℕ}

def Anchored (R : Domain A.action P) : Prop :=
  ∀ (g : A.ambient) (i : X), R.action.act (R.anchor i) g = R.anchor (g.val.outer⁻¹ i) ↔
    g.val.base i = 1

namespace Anchored

theorem regular (A : Layout G X ι) (xs : List X)
    (ls : ∀ x, List (A.locals (A.color x))) (hx : ∀ x, x ∈ xs)
    (hl : ∀ x g, g ∈ ls x) : Anchored (A.domain xs ls hx hl) := by
  intro g i
  change A.mixedAction.act (A.identityPoint i) g = A.identityPoint _ ↔ _
  rw [← A.embed_injective.eq_iff,A.identityPoint_apply]
  exact ⟨fun h => congrArg Prod.snd h,fun h => by rw [h]; rfl⟩

theorem kept {R : Domain A.action P} (h : Anchored R) (B : Finset X) :
    Anchored (A.keptDomain B R) := by
  intro g i
  have hi : (inflate g.val).outer⁻¹ i.val = (g.val.outer⁻¹ i).val := by
    apply (inflate g.val).outer.injective
    rw [(inflate_in _ _).1]
    simp
  have e := h (A.included B g) i.val
  change _ = R.anchor ((inflate g.val).outer⁻¹ i.val) ↔
    (inflate g.val).base i.val = 1 at e
  rw [hi,(inflate_in _ i).2] at e
  exact e

theorem child [Fintype P] [DecidableEq P] [DecidableEq G] [Finite L]
    (R : Presentation A η P t) (h : Anchored R.domain)
    (p : Tables.Roster ((subsets A.action).comap η)) (i : p.Index) :
    Anchored (R.child p i).domain :=
  h.kept (p.atRow i)

theorem pure {R : Domain A.action P} (h : Anchored R) (B : Finset X) (g : A.batch B) :
    (∀ i, R.action.act (R.anchor i) g.val = R.anchor (g.val.val.outer⁻¹ i)) ↔
      g ∈ A.pureSub B := by
  simp only [h g.val]
  exact ⟨fun hz => ⟨g.property,hz⟩,fun hg => hg.2⟩

end Anchored
end GI.Position.Batches.Mixed
