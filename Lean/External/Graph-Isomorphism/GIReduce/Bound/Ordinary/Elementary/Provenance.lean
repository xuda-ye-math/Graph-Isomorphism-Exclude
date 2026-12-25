module

public import GIReduce.Bound.Ordinary.Elementary.SectionSource
public import GIReduce.Bound.Ordinary.Elementary.Resolve
public import GIReduce.Vector.Affine.Principal.Chain

@[expose] public section

/-!
# Permutation sources for all top-only homogeneous children

The conjugation source survives descent to the top, restriction to
the final subgroup and projection to its final module. Its ambient
group remains the given permutation cover throughout. In particular
the dimension is at most the square of the original point count.
-/

noncomputable section

namespace GI.Vector.Source.Origin

open GI.FiniteAlgebra

variable {p : ℕ} [Fact p.Prime] {H D E V : Type} [Group H] [Group D] [Group E]
    [AddCommGroup V] [Module (ZMod p) V] {ρ : LinearRight (ZMod p) D V}
    (S : Origin H ρ)

def descend (σ : LinearRight (ZMod p) E V) (f : D →* E)
    (hf : Function.Surjective f) (he : ∀ g, σ.act (f g) = ρ.act g) : Origin H σ where
  A := S.A
  project := S.project
  mul := S.mul
  onto := S.onto
  lift := by
    intro x
    obtain ⟨g,rfl⟩ := hf x
    obtain ⟨u,hu,hi⟩ := S.lift g
    exact ⟨u,by simpa only [Realizes,he] using hu,by simpa only [Realizes,← map_inv,he] using hi⟩

include S in
theorem card [Finite H] : Nat.card V ≤ Nat.card H :=
  (Nat.card_le_card_of_surjective S.project S.onto).trans S.A.card_le_card_group

end GI.Vector.Source.Origin

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Faithful.Layer GI.Vector.Source
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    (x : Call F hd k) (t : Top x) (C : t.frame.Restriction)

def top_origin : Origin j.cover.group t.frame.action :=
  x.request.task.origin.descend t.frame.action (x.request.task.top F).rangeRestrict
    (x.request.task.top F).rangeRestrict_surjective (fun g => (t.formula g).1)

def child_origin : Origin j.cover.group C.child.action :=
  (top_origin x t).pull C.child.action C.embed C.project C.onto C.equivariant

theorem child_card : Nat.card C.child.V ≤ Nat.card j.cover.group :=
  (child_origin x t C).card

theorem child_degree : C.child.dimension ≤ j.degree^2 := by
  have h := card_le_degree_pow j.base.domain.ρ j.base.domain.faithful
  rw [Nat.card_fin,← Nat.pow_two] at h
  exact C.child.dimension_le ((child_card x t C).trans h)

theorem child_dimension : C.child.dimension ≤ j.measure^2 :=
  (child_degree x t C).trans (Nat.pow_le_pow_left j.degree_le_measure _)

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
