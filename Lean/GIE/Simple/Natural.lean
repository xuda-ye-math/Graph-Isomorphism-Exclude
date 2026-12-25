module

public import GIE.Simple.Orders
public import GITheory.Table.Label.Letters
public import Integration.LogSquared.PrimitiveOrder

@[expose] public section

/-! # Alternating letters, local double transitivity and the ordering cutoff -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.FiniteAlgebra.Transport GIE.Labels GI.LogSquared
open GI.LogSquared.QuotientChief GIE.Machine
open scoped Classical

open GI.RAM.First.Affine.Chart Equiv
open GIE.Tuples (Tuple rename)

variable {q : Gap} {u k : ℕ}
open GI.Tables.Label GI.Tables.Label.Columns
variable {T : Type} [Group T] {r : ℕ}

open Decode MulAction

variable (hv : 7 ≤ u)

theorem natural_inner (v : Alt u) : decode hv (MulAut.conj v) = v.val := by
  rw [← MulAut.conjNormal_val,decode_conj]

def natural : Alphabet (Alt u) u where
  t := Letters.marker hv
  nt := Letters.marker_ne hv
  perm := decode hv
  visible := by
    by_contra! h
    apply Letters.marker_ne hv
    apply Subtype.ext
    apply Perm.ext
    intro x
    have e := h (Letters.marker hv) x
    rw [natural_inner] at e
    exact e

theorem natural_double (h : 7 ≤ u) :
    IsMultiplyPretransitive (alternatingGroup (Fin u)) (Fin u) 2 := by
  have := alternatingGroup.isMultiplyPretransitive (Fin u)
  exact isMultiplyPretransitive_of_le (n := Nat.card (Fin u)-2)
    (by rw [Nat.card_fin]; omega) (Nat.sub_le _ _)

namespace Chart

variable [IsSimpleGroup (Alt u)] [Group.IsPerfect (Alt u)] (c : Chart q r (Alt u)) {hr : 0 < r}

theorem local_double (h : (detector c (natural hv) hr).agrees) (i : Fin r) :
    IsMultiplyPretransitive (localGroup c (natural hv) i) (Fin u) 2 := by
  apply is_two_pretransitive_iff.mpr
  intro x y z w hxy hzw
  obtain ⟨v,a,b⟩ := is_two_pretransitive_iff.mp (natural_double hv) hxy hzw
  obtain ⟨p,hp,⟨pi,ei⟩,_,ej⟩ := imitate c _ h i i x y (fun _ => v)
  have e : (natural hv).perm (MulAut.conj v) = v.val := natural_inner hv v
  rw [e] at ei ej
  exact ⟨⟨_,p,hp,pi,rfl⟩,ei.trans a,ej.trans b⟩

theorem all_even (le : u ≤ q.b) (h : (detector c (natural hv) hr).agrees)
    (t : ¬ hit (probe c (natural hv))) (i : Fin r) :
    alternatingGroup (Fin u) ≤ localGroup c (natural hv) i := by
  by_contra d
  have a := GI.LogSquared.double_order _ (by rw [Nat.card_fin]; omega) (local_double hv c h i) d
  rw [Nat.card_fin] at a
  have bound : Nat.card (localGroup c (natural hv) i) ≤ q.scale^14 := by
    apply a.trans
    unfold scale Scales.P Scales.r
    rw [← pow_mul,mul_comm 14]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      ((Nat.log_le_clog _ _).trans (Nat.clog_mono_right 2 (le.trans (Nat.le_add_right _ 2)))) _))
  apply d
  intro v hv'
  have u' := order_present c (natural hv) i bound t (⟨v,hv'⟩ : Alt u)
  change decode hv _ ∈ _ at u'
  rw [natural_inner] at u'
  exact u'

theorem natural_split (le : u ≤ q.b) (h : (detector c (natural hv) hr).agrees)
    (t : ¬ hit (probe c (natural hv))) : q.split := by
  apply separate c _ (independent c _ h)
  intro i
  constructor
  rintro _ ⟨x,rfl⟩ v
  obtain ⟨p,hp,pi,m⟩ := all_even hv c le h t i v.property
  have a := Decode.right hv (spin c (natural hv) i p)
  change Decode.perm hv _ = v.val at m
  rw [m,MulAut.conjNormal_val] at a
  refine ⟨rotated p⁻¹ (q.P.inv_mem hp) x,?_⟩
  have b := evaluate c (natural hv) p hp x i
  rw [pi,← a,MulAut.conj_apply] at b
  exact b.symm

end Chart

end GIE.Descent.Gap
