module

public import GITheory.Table.Fixed.Sections
public import GIReduce.Table.Fixed.Split.Mass

@[expose] public section

/-!
# A split from a single lifted element

The only computational data in an atom is an ambient permutation. Its
image lies in some simple subnormal subgroup of the given quotient.
The subgroup itself and its generators are never requested. All normal
closure and containment tests use the faithful permutation domain.
-/

namespace GI.Tables.Fixed.Node

open GI.ChiefStep

variable {d k : ℕ} {x : ImageTask d k} (B U : Node x)

def image (g : x.P) (hg : g ∈ U.group) : sectionGroup B.group U.group :=
  ⟨QuotientGroup.mk' B.group g, g, hg, rfl⟩

theorem image_one (g : x.P) (hg : g ∈ U.group) :
    B.image U g hg = 1 ↔ g ∈ B.group := by
  rw [Subtype.ext_iff]
  exact QuotientGroup.eq_one_iff _

structure Atom where
  elem : x.P
  inside : elem ∈ U.group
  outside : elem ∉ B.group
  simple : ∃ A : Subgroup (sectionGroup B.group U.group),
    A.IsSubnormal ∧ IsSimpleGroup A ∧ B.image U elem inside ∈ A

theorem exists_atom (h : B.group < U.group) : Nonempty (B.Atom U) := by
  have ht : sectionGroup B.group U.group ≠ ⊥ := by
    intro he
    have hu := (Subgroup.map_eq_bot_iff _).mp he
    rw [QuotientGroup.ker_mk'] at hu
    exact h.not_ge hu
  have := (Subgroup.nontrivial_iff_ne_bot _).mpr ht
  obtain ⟨A,hs,ha⟩ := Component.exists_subnormal (sectionGroup B.group U.group)
  obtain ⟨y,hy⟩ := exists_ne (1 : A)
  obtain ⟨g,hg,he⟩ := y.val.property
  have hv : B.image U g hg = y.val := Subtype.ext he
  refine ⟨g, hg, fun hb => hy (Subtype.ext (hv.symm.trans ((B.image_one U g hg).mpr hb))),
    A, hs, ha, hv.symm ▸ y.property⟩

theorem spans (a : B.Atom U) (he : U.group ≤ (B.grow a.elem).group) :
    let _ := section_normal (B := B.group) (U := U.group)
    Component.Spans (B.image U a.elem a.inside) := by
  intro _ N hn ha
  apply Subgroup.map_le_iff_le_comap.mpr
  apply he.trans
  apply B.grow_le _ ha
  exact (QuotientGroup.ker_mk' _).symm.le.trans ((QuotientGroup.mk' _).ker_le_comap _)

theorem chief_of_atom (h : B.group < U.group) (hp : Group.IsPerfect (sectionGroup B.group U.group))
    (a : B.Atom U) (he : U.group ≤ (B.grow a.elem).group) : ChiefStep B.group U.group := by
  let _ := section_normal (B := B.group) (U := U.group)
  obtain ⟨A,hs,ha,hv⟩ := a.simple
  have hn := mt (B.image_one U a.elem a.inside).mp a.outside
  exact Component.chief h (Component.minimal _ hn (B.spans U a he) hs hv)

def useAtom (h : B.group < U.group) (hp : Group.IsPerfect (sectionGroup B.group U.group))
    (a : B.Atom U) : Verdict B U :=
  letI := U.leTest (B.grow a.elem)
  if he : U.group ≤ (B.grow a.elem).group then .chief (B.chief_of_atom U h hp a he)
  else B.split U h a.elem ⟨a.inside, a.outside, he⟩

end GI.Tables.Fixed.Node
