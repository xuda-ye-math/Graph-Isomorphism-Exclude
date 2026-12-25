module

public import GITheory.Group.Services.Search.Piece
public import GITheory.Table.Fixed.Component

@[expose] public section

/-!
# Two normal-piece searches isolate a simple factor

Suppose all conjugates of a perfect simple subgroup normalize it.
If a normal piece contains an element not centralizing this subgroup,
the piece is nonabelian and contains the subgroup as a normal subgroup.
A second normal piece containing such an element must be precisely the
given simple subgroup.
-/

namespace GI.Tables.Fixed.Recognition

open GI.Service Subgroup

variable {G : Type} [Group G] {A : Subgroup G} [IsSimpleGroup A] [Group.IsPerfect A]
    {n m : ℕ}

theorem caught (hs : A.IsSubnormal) (P : Piece G n) {g : G} (hg : g ∈ P.sub)
    (hc : g ∉ centralizer (A : Set G)) : A ≤ P.sub ∧ MinimalNormal P.sub := by
  have hle : A ≤ P.sub := by
    by_contra hn
    exact hc (le_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp
      (Component.centralizes hs (Component.simple_inf hn))) hg)
  refine ⟨hle,P.kind.resolve_left ?_⟩
  intro ha
  have hh := le_centralizer_iff_isMulCommutative.mpr ha hg
  exact hc (centralizer_le (show (A : Set G) ⊆ P.sub from hle) hh)

theorem isolated (h : A ≤ (normalizer (A : Set G)).normalCore) (P : Piece G n)
    (Q : Piece P.sub m) {g : P.sub} (hg : g ∈ Q.sub) (hc : g.val ∉ centralizer (A : Set G)) :
    Q.sub.map P.sub.subtype = A := by
  let K := (normalizer (A : Set G)).normalCore
  have hs := IsSubnormal.step A K h (inferInstance : K.Normal).isSubnormal
    ((normal_subgroupOf_iff_le_normalizer h).mpr (normalCore_le _))
  obtain ⟨hle,hm⟩ := caught hs P g.property hc
  have hp : P.sub ≤ K := hm.inf_eq_bot_or_le.resolve_left fun he =>
    (Subgroup.isSimpleGroup_iff.mp (inferInstance : IsSimpleGroup A)).1
      (bot_unique ((le_inf hle h).trans he.le))
  let B := A.subgroupOf P.sub
  have hb : B.Normal := (normal_subgroupOf_iff_le_normalizer hle).mpr
    (hp.trans (normalCore_le _))
  let e : B ≃* A := subgroupOfEquivOfLe hle
  have : IsSimpleGroup B := e.isSimpleGroup
  have : Group.IsPerfect B := Group.IsPerfect.ofSurjective
    (f := e.symm.toMonoidHom) e.symm.surjective
  have hn : g ∉ centralizer (B : Set P.sub) := by
    intro hz
    apply hc
    apply mem_centralizer_iff.mpr
    intro a ha
    exact congrArg Subtype.val (mem_centralizer_iff.mp hz ⟨a,hle ha⟩ ha)
  obtain ⟨ht,hu⟩ := caught hb.isSubnormal Q hg hn
  have he := (hu.minimal B hb ht).resolve_left
    (Subgroup.isSimpleGroup_iff.mp (inferInstance : IsSimpleGroup B)).1
  rw [← he]
  exact map_subgroupOf_eq_of_le hle

end GI.Tables.Fixed.Recognition
