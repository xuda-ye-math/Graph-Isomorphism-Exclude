module

public import GIReduce.Bound.Height.Rows.Symbol
public import GITheory.Group.Semisimple.Outer

@[expose] public section

/-!
# Faithfulness of the displayed automorphisms

An element is determined by its conjugation action on the symbols.
An automorphism fixing the symbols centralizes the image of every
inner automorphism and therefore fixes every group element.
-/

namespace GI.Faithful.Rows.Alphabet

open GI.Height GI.Tables.Fixed.Recognition Function

variable {T : Type} [Group T] [DecidableEq T] (a : Alphabet T)

def perm : MulAut T →* Equiv.Perm a.Index where
  toFun e := {
    toFun := a.transport a e
    invFun := a.transport a e.symm
    left_inv i := by
      apply a.nodup.injective_get
      rw [a.transported,a.transported]
      ext x
      rw [Finset.mem_map_equiv]
      exact Finset.mem_map' e.toEquiv.toEmbedding
    right_inv i := by
      apply a.nodup.injective_get
      rw [a.transported,a.transported]
      ext x
      rw [Finset.mem_map_equiv]
      exact Finset.mem_map' e.symm.toEquiv.toEmbedding
  }
  map_one' := by
    apply Equiv.ext
    intro i
    apply a.nodup.injective_get
    exact (a.transported a 1 i).trans (Finset.ext fun x => Finset.mem_map' (1 : MulAut T).toEquiv.toEmbedding)
  map_mul' e f := by
    apply Equiv.ext
    intro i
    apply a.nodup.injective_get
    change a.points.get (a.transport a (e*f) i) =
      a.points.get (a.transport a e (a.transport a f i))
    rw [a.transported,a.transported,a.transported,Finset.map_map]
    rfl

theorem get_perm (e : MulAut T) (i : a.Index) :
    a.points.get (a.perm e i) = (a.points.get i).map e.toEquiv.toEmbedding :=
  a.transported a e i

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem distinguishes (g h : T)
    (he : ∀ p ∈ a.points, Sample.rename g p = Sample.rename h p) : g = h := by
  by_cases hv : letters T < 9
  · apply Simple.conj_injective
    ext t
    have ht := he {t} ((a.small hv _).mpr ⟨t,rfl⟩)
    rw [Sample.rename,Sample.rename,Finset.map_singleton,Finset.map_singleton,
      Finset.singleton_inj] at ht
    exact ht
  obtain ⟨e⟩ := (letters_mem (by omega : 5 ≤ letters T)).2
  obtain ⟨z,hm,ha⟩ := a.large _ (by omega) e
  apply e.injective
  apply Subtype.ext
  apply Equiv.ext
  intro x
  have hx := he (z.profile e x) (by rw [ha]; exact (hm.represented _).mpr ⟨x,rfl⟩)
  rw [hm.transported,hm.transported] at hx
  exact hm.distinguish hx

theorem inner_injective : Injective (a.perm.comp (MulAut.conj (G := T))) := by
  intro g h he
  apply a.distinguishes
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  have hm : a.perm (MulAut.conj g) = a.perm (MulAut.conj h) := he
  exact (a.get_perm (MulAut.conj g) i).symm.trans
    ((congrArg (fun q : Equiv.Perm _ => a.points.get (q i)) hm).trans (a.get_perm _ _))

theorem faithful : Injective a.perm := by
  intro e f he
  ext g
  apply a.inner_injective
  have hk (t : MulAut T) : MulAut.conj (t g) = t * MulAut.conj g * t⁻¹ := by
    ext x
    change t g * x * (t g)⁻¹ = t (g * t.symm x * g⁻¹)
    rw [map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply]
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hk,hk,map_mul,map_mul,map_inv,
    map_mul,map_mul,map_inv,he]

end GI.Faithful.Rows.Alphabet
