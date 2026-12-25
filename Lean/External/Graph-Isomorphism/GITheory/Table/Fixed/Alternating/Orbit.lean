module

public import GITheory.Table.Fixed.Alternating.Letter
public import GITheory.Group.Services.FactorList

@[expose] public section

/-!
# Listing the conjugacy class of a single three-cycle

Each candidate is an element of the abstract group. The enumeration
cap is the cube of the supplied degree bound. The isomorphism to a
natural alternating group is used only in the proof of the cap and
completeness.
-/

namespace GI.Tables.Fixed.Recognition

open Equiv GI.Sift GI.Tables.Label.Decode

variable {T : Type} [Group T] {v d : ℕ}

structure Sample (T : Type) [Group T] (d : ℕ) where
  generators : List T
  generated : listGroup generators = ⊤
  marker : T
  witness : ∃ v, 9 ≤ v ∧ v ≤ d ∧ ∃ f : T ≃* Alt v, (f marker).val.IsThreeCycle

def conjugate (T : Type) [Group T] : RightAction T T where
  act y g := g⁻¹ * y * g
  act_one y := by simp
  act_mul y g h := by simp [mul_assoc]

namespace Sample

variable (z : Sample T d) (f : T ≃* Alt v)

def image (g : T) : Perm (Fin v) := (f g).val

theorem image_mul (g h : T) : image f (g * h) = image f g * image f h := by
  rw [image,map_mul]; rfl

theorem image_inv (g : T) : image f g⁻¹ = (image f g)⁻¹ := by
  rw [image,map_inv]; rfl

theorem injective : Function.Injective (image f) := Subtype.val_injective.comp f.injective

theorem image_conj (g h : T) : image f ((conjugate T).act g h) =
    (image f h)⁻¹ * image f g * (image f h)⁻¹⁻¹ := by
  rw [inv_inv,conjugate,image_mul,image_mul,image_inv]

theorem triple_conj {g : T} (hg : (image f g).IsThreeCycle) (h : T) :
    (image f ((conjugate T).act g h)).IsThreeCycle := by
  rw [← card_support_eq_three_iff,image_conj,Perm.card_support_conj,hg.card_support]

theorem triple_reached (hv : 9 ≤ v) (hm : (image f z.marker).IsThreeCycle) {g : T}
    (hg : (image f g).IsThreeCycle) : ∃ h, (conjugate T).act z.marker h = g := by
  obtain ⟨p,hp⟩ := isConj_iff.mp (alternatingGroup.isThreeCycle_isConj
    (σ := f z.marker) (τ := f g) (by rw [Nat.card_fin]; omega) hm hg)
  obtain ⟨h,rfl⟩ := f.surjective p
  refine ⟨h⁻¹,f.injective ?_⟩
  change f (h⁻¹⁻¹ * z.marker * h⁻¹) = _
  rw [inv_inv,map_mul,map_mul,map_inv]
  exact hp

private theorem cover_triples :
    ∃ u : Fin v × Fin v × Fin v → T, ∀ g : T, (image f g).IsThreeCycle → ∃ i, u i = g := by
  classical
  let σ := fun i : Fin v × Fin v × Fin v => swap i.1 i.2.1 * swap i.2.1 i.2.2
  let u := fun i => if h : σ i ∈ Alt v then f.symm ⟨σ i,h⟩ else 1
  refine ⟨u,?_⟩
  intro g hg
  obtain ⟨x,hx⟩ := hg.isCycle.nonempty_support
  let i := (x,image f g x,image f g (image f g x))
  have he : σ i = (f g).val := (hg.eq_swap_mul_swap_iff_mem_support.mpr hx).symm
  refine ⟨i,?_⟩
  unfold u
  rw [dite_eq_left (show σ i ∈ Alt v from he.symm ▸ (f g).property)]
  exact (congrArg f.symm (Subtype.ext he)).trans (f.symm_apply_apply g)

variable [DecidableEq T]

def triples := (stages (conjugate T) z.marker z.generators (d ^ 3)).map
  ((conjugate T).act z.marker)

theorem distinct : z.triples.Nodup := stages_nodup _ _ _ _

theorem spec (hv : 9 ≤ v) (hd : v ≤ d) (hm : (image f z.marker).IsThreeCycle) :
    z.triples.length ≤ d ^ 3 ∧ ∀ g, g ∈ z.triples ↔ (image f g).IsThreeCycle := by
  obtain ⟨u,hu⟩ := cover_triples f
  have hcover (g : T) (_ : g ∈ listGroup z.generators) :
      ∃ i, u i = (conjugate T).act z.marker g := hu _ (triple_conj f hm g)
  have hlen : Nat.card (Fin v × Fin v × Fin v) ≤ d ^ 3 := by
    rw [Nat.card_prod,Nat.card_prod,Nat.card_fin,← pow_two,← pow_succ']
    exact Nat.pow_le_pow_left hd _
  constructor
  · rw [triples,List.length_map,← reached_card]
    exact (reached_bound _ _ _ u hcover _).trans hlen
  intro g
  rw [triples,List.mem_map]
  constructor
  · rintro ⟨h,_,rfl⟩
    exact triple_conj f hm h
  intro hg
  obtain ⟨h,rfl⟩ := z.triple_reached f hv hm hg
  exact (mem_reached _ _ _).mp (reached_complete _ _ _ u hcover _ hlen
    (show h ∈ listGroup z.generators from z.generated.symm ▸ Subgroup.mem_top _))

theorem length : z.triples.length ≤ d ^ 3 := by
  obtain ⟨_,hv,hd,_,hm⟩ := z.witness
  exact (z.spec _ hv hd hm).1

end Sample

end GI.Tables.Fixed.Recognition
