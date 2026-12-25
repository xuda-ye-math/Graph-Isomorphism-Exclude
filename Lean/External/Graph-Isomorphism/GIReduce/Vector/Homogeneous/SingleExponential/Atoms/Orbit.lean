module

public import GIReduce.Vector.Homogeneous.SingleExponential.Atoms.Marker
public import GIReduce.Bound.Height.Rows.Size

@[expose] public section

/-!
# A bound for the orbit of the selected atom

A three-cycle in every alternating identification remains a three-cycle
after every automorphism of the component. The bounded triple list thus
covers the automorphism orbit. For the other components the displayed
regular alphabet bounds the whole group.
-/

namespace GI.Vector.Homogeneous.Split.Atoms

open GI.Service GI.Tables.Fixed Subgroup GI.MinimalNormal

open GI.Height GI.Faithful.Rows GI.Simple GI.Tables.Fixed.Recognition GI.Tables.Label.Decode

variable {T K : Type} [Group T] [Group K]

theorem images_found [DecidableEq T] [Finite K] {d n : ℕ}
    (l : List T) (hl : listGroup l = ⊤) (x : Found T d n)
    (hd : 9 ≤ d) (e : T ≃* Alt d) (f : T ≃* K) :
    Nat.card (images (f x.marker)) ≤ d ^ 3 := by
  let z : Sample T d := ⟨l,hl,x.marker,⟨d,hd,le_rfl,e,x.triple d hd le_rfl e⟩⟩
  let g : Fin z.triples.length → K := fun i => f (z.triples.get i)
  have hsub : images (f x.marker) ⊆ Set.range g := by
    rintro _ ⟨q,rfl⟩
    let t := f.symm (q (f x.marker))
    have ht : t ∈ z.triples := ((z.spec e hd le_rfl (x.triple d hd le_rfl e)).2 t).mpr
      (x.triple d hd le_rfl (((f.trans q).trans f.symm).trans e))
    obtain ⟨j,he⟩ := List.mem_iff_get.mp ht
    exact ⟨j,(congrArg f he).trans (f.apply_symm_apply _)⟩
  refine (Nat.card_le_card_of_injective _ (Set.inclusion_injective hsub)).trans ?_
  refine (Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := g))).trans ?_
  rw [Nat.card_fin]
  exact z.length

namespace Slice

variable {G H X : Type} [Group G] [Group H] [Fintype X] [DecidableEq X] [DecidableEq H]
    (u : Slice H G X) (ha : SimpleAt u.value) (hp : Group.IsPerfect (hull u.value))

attribute [local instance] exposed_simple exposed_perfect

abbrev alphabet := Alphabet.compute (u.exposed ha hp).gens
  (u.exposed ha hp).generated (u.exposed ha hp).domain

theorem selected_bound :
    Nat.card (images (u.selected ha hp)) ≤ (u.alphabet ha hp).points.length ^ 3 := by
  have := u.finite
  have : IsSimpleGroup (hull u.descend.value) := u.simple ha hp
  obtain ⟨f,hf⟩ := (u.exposed ha hp).simple
  by_cases h : u.degree ha hp = 0
  · rw [(u.alphabet ha hp).small_card (u.small ha hp h)]
    exact (images_bound _).trans ((Nat.card_congr f.symm.toEquiv).le.trans
      (Nat.le_self_pow (by decide) _))
  obtain ⟨hd,⟨e⟩⟩ := u.natural ha hp h
  have he := letters_eq (show 5 ≤ u.degree ha hp by omega) e
  rw [(u.alphabet ha hp).large_card (he.ge.trans' hd),he]
  have eq : u.selected ha hp = f (u.found ha hp h).marker := by
    unfold selected
    rw [u.picked_large ha hp h]
    exact hf _
  rw [eq]
  exact images_found _ (u.exposed ha hp).generated (u.found ha hp h) hd e f

variable {d c : ℕ}

theorem embeds (hg : GammaHat d (hull u.value)) : EmbedsSym d (u.exposed ha hp).A := by
  have : IsSimpleGroup (hull u.descend.value) := u.simple ha hp
  obtain ⟨f,_⟩ := (u.exposed ha hp).simple
  exact (GammaHat.of_injective f.toMonoidHom f.injective (hg.subgroup _)).simple

theorem orbit_bound (hg : GammaHat d (hull u.value)) (hc : ExceptionalOrder.{0} d c) :
    Nat.card (Set.range ((conjugation u.π).act (u.π (u.marked ha hp)))) ≤
      Fintype.card X ^ 2 * ((Scales.mk d).P ^ sparseExponent c 0) ^ 3 := by
  have : Finite H := Finite.of_injective _ u.D.faithful
  have := u.finite
  have hcard := (Nat.card_le_card_of_surjective u.π u.onto).trans
    (card_le_degree_pow u.D.ρ u.D.faithful)
  rw [Nat.card_eq_fintype_card (α := X),← Nat.pow_two] at hcard
  refine (conjugates_bound ha hp u.π (u.selected ha hp)).trans ?_
  exact Nat.mul_le_mul ((Nat.log_mono_right hcard).trans (Nat.log_pow (by decide) _).le)
    ((u.selected_bound ha hp).trans (Nat.pow_le_pow_left
      ((u.alphabet ha hp).size hc (u.embeds ha hp hg)) _))

end Slice

end GI.Vector.Homogeneous.Split.Atoms

