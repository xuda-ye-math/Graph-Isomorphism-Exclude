module

public import GITheory.Algebra.Finite.Cancellation

@[expose] public section

/-!
# Module isomorphism as conjugacy of the two projections

A generator label may act by any endomorphism. No invertibility or
semisimplicity assumption is imposed. A bijective intertwiner swaps the
summands by an involution. Conversely, the lower-left block of a
conjugating unit is itself a bijective intertwiner.
-/

noncomputable section

namespace GI.FiniteAlgebra.Intertwiner

open Module

variable {F V W J : Type*} [Field F] [AddCommGroup V] [AddCommGroup W]
  [Module F V] [Module F W] (g : J → End F V) (h : J → End F W)

def Valid (T : V →ₗ[F] W) : Prop :=
  Function.Bijective T ∧ ∀ i v, T (g i v) = h i (T v)

def diagonal (i : J) : End F (V × W) := (g i).prodMap (h i)

def commutant : Subalgebra F (End F (V × W)) :=
  Subalgebra.centralizer F (Set.range (diagonal g h))

theorem mem_commutant {u : End F (V × W)} :
    u ∈ commutant g h ↔ ∀ i z, diagonal g h i (u z) = u (diagonal g h i z) := by
  rw [commutant, Subalgebra.mem_centralizer_iff]
  constructor
  · exact fun hc i z => LinearMap.congr_fun (hc _ (Set.mem_range_self i)) z
  · rintro he _ ⟨i,rfl⟩
    exact LinearMap.ext (he i)

def left : commutant g h :=
  ⟨LinearMap.prodMap (LinearMap.id : End F V) (0 : End F W),
    (mem_commutant g h).mpr (fun _ _ => by simp [diagonal])⟩

def right : commutant g h :=
  ⟨LinearMap.prodMap (0 : End F V) (LinearMap.id : End F W),
    (mem_commutant g h).mpr (fun _ _ => by simp [diagonal])⟩

theorem left_idem : IsIdempotentElem (left g h) := Subtype.ext (LinearMap.ext fun _ => rfl)
theorem right_idem : IsIdempotentElem (right g h) := Subtype.ext (LinearMap.ext fun _ => rfl)

theorem complement : left g h + right g h = 1 := by
  apply Subtype.ext
  apply LinearMap.ext
  rintro ⟨v,w⟩
  change (v, (0 : W)) + (0,w) = (v,w)
  simp

def block (u : commutant g h) : V →ₗ[F] W :=
  (LinearMap.snd F V W).comp (u.val.comp (LinearMap.inl F V W))

theorem block_apply (u : commutant g h) (v : V) : block g h u v = (u.val (v,0)).2 := rfl

theorem block_valid {u : commutant g h} (hu : IsUnit u) (hc : u * left g h = right g h * u) :
    Valid g h (block g h u) := by
  have hb : Function.Bijective u.val :=
    (Module.End.isUnit_iff u.val).mp (hu.map (commutant g h).val)
  have he (v : V) (w : W) : u.val (v,0) = (0,(u.val (v,w)).2) :=
    LinearMap.congr_fun (congrArg Subtype.val hc) (v,w)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v v' hv
    rw [block_apply, block_apply] at hv
    have he' : u.val (v,0) = u.val (v',0) :=
      (he v 0).trans ((congrArg (fun a : W => ((0 : V),a)) hv).trans (he v' 0).symm)
    exact congrArg Prod.fst (hb.1 he')
  · intro w
    obtain ⟨⟨v,z⟩,hv⟩ := hb.2 (0,w)
    exact ⟨v, by rw [block_apply, he v z, hv]⟩
  · intro i v
    have hl := (mem_commutant g h).mp u.property i (v,0)
    change (g i (u.val (v,0)).1,h i (u.val (v,0)).2) = u.val (g i v,h i 0) at hl
    rw [map_zero] at hl
    exact congrArg Prod.snd hl.symm

def swapMap (E : V ≃ₗ[F] W) : End F (V × W) :=
  (E.symm.toLinearMap.comp (LinearMap.snd F V W)).prod
    (E.toLinearMap.comp (LinearMap.fst F V W))

theorem valid_conjugate {T : V →ₗ[F] W} (ht : Valid g h T) :
    Cut.Conjugate (left g h) (right g h) := by
  let E := LinearEquiv.ofBijective T ht.1
  have hi (i : J) (v : V) : E (g i v) = h i (E v) := ht.2 i v
  have hi' (i : J) (w : W) : g i (E.symm w) = E.symm (h i w) := by
    apply E.injective
    rw [hi, E.apply_symm_apply, E.apply_symm_apply]
  have hm : swapMap E ∈ commutant g h := by
    apply (mem_commutant g h).mpr
    rintro i ⟨v,w⟩
    exact Prod.ext (hi' i w) (hi i v).symm
  let u : commutant g h := ⟨swapMap E,hm⟩
  have he : u*u=1 := by
    apply Subtype.ext
    apply LinearMap.ext
    rintro ⟨v,w⟩
    exact Prod.ext (E.symm_apply_apply v) (E.apply_symm_apply w)
  refine ⟨u, ⟨⟨u,u,he,he⟩,rfl⟩, ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  rintro ⟨v,w⟩
  exact Prod.ext (map_zero E.symm) rfl

theorem conjugate_iff :
    Cut.Conjugate (left g h) (right g h) ↔ ∃ T : V →ₗ[F] W, Valid g h T := by
  constructor
  · rintro ⟨u,hu,hc⟩
    exact ⟨_,block_valid g h hu hc⟩
  · rintro ⟨T,ht⟩
    exact valid_conjugate g h ht

end GI.FiniteAlgebra.Intertwiner
