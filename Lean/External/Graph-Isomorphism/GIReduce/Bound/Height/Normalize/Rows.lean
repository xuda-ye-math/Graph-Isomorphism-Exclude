module

public import GIReduce.Bound.Height.Joined.Pair
public import GIReduce.Bound.Height.Meeting.Embed
public import GIReduce.Bound.Height.AlignedTables.Profile

@[expose] public section

/-!
# Independent envelopes of paired row maps

A possible top must occur even when there are no rows. At that top
we retain a separate witness for each full row of the second side.
On the shifted equality relation these choices also determine the
first side. The operation is monotone, extensive on the equality
relation and idempotent.
-/

namespace GI.Faithful.Linked.Presented.Side

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)

variable (u : Perm n) (X : Set (A.Product B))

def possible (p : A.Product B) : Prop :=
  ∃ q ∈ X, B.projection.read q.2 = B.projection.read p.2

def possibleRow (p : A.Product B) (i : Fin k) : Prop :=
  ∃ q ∈ X, B.projection.read q.2 = B.projection.read p.2 ∧
    ∀ y, x.P.owner y = i → B.projection.value q.2 y = B.projection.value p.2 y

def envelope : Set (A.Product B) :=
  {p | p ∈ A.equality B u ∧ A.possible B X p ∧ ∀ i, A.possibleRow B X p i}

def FullRows : Prop := A.envelope B u X ≤ X

theorem envelope_le : A.envelope B u X ⊆ A.equality B u := fun _ h => h.1

theorem extensive (h : X ⊆ A.equality B u) : X ⊆ A.envelope B u X :=
  fun p hp => ⟨h hp,⟨p,hp,rfl⟩,fun _ => ⟨p,hp,rfl,fun _ _ => rfl⟩⟩

theorem envelope_mono {X Y : Set (A.Product B)} (h : X ⊆ Y) :
    A.envelope B u X ⊆ A.envelope B u Y := by
  rintro p ⟨hp,⟨t,ht,he⟩,hr⟩
  refine ⟨hp,⟨t,h ht,he⟩,fun i => ?_⟩
  obtain ⟨q,hq,hq',hy⟩ := hr i
  exact ⟨q,h hq,hq',hy⟩

theorem envelope_full : A.FullRows B u (A.envelope B u X) := by
  rintro p ⟨hp,⟨t,⟨_,⟨b,hb,hb'⟩,_⟩,ht⟩,hr⟩
  refine ⟨hp,⟨b,hb,hb'.trans ht⟩,fun i => ?_⟩
  obtain ⟨q,hq,he,hf⟩ := hr i
  obtain ⟨v,hv,hv',hv''⟩ := hq.2.2 i
  exact ⟨v,hv,hv'.trans he,fun y hy => (hv'' y hy).trans (hf y hy)⟩

end GI.Faithful.Linked.Presented.Side

namespace GI.Faithful.Linked.Presented.Common

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (C : x.Common)

def Independent : Prop := ∀ (g : C.projection.top.ker) (i : Fin k),
  (x.P.patch i (C.kernel g)).val ∈ C.group

end GI.Faithful.Linked.Presented.Common
