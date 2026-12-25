module

public import GITheory.Table.Fixed.Pair
public import GIReduce.Table.Fixed.Joint.Price

@[expose] public section

/-!
# The group data of a nonabelian merge

The section has the row action, the two normal subgroups, and the
index of the source parent. Neither the matching cells nor a target
transporter are included. The two-coordinate extension is generated
using one compressed row stabilizer and the given upper generators.
-/

namespace GI.Tables.Fixed.Joint

open GI.Faithful GI.ChiefStep

structure Section (d s : ℕ) (H : Type) [Group H] where
  base : Numbered d s H
  length : base.gens.length ≤ s ^ 2
  n : ℕ
  B : Subgroup H
  U : Subgroup H
  [lower : B.Normal]
  [upper : U.Normal]
  factor : Factor s B U
  nonabelian : ¬ IsMulCommutative (sectionGroup B U)
  source : RightAction H (Fin n)
  kernel : B ≤ source.toPerm.ker
  a : Fin (factor.orbits source).count

attribute [instance] Section.lower Section.upper

namespace Section

variable {G H : Type} [Group G] [Group H] {s d : ℕ} {R : Numbered d s G}

def ofJob (S : Scope R H) (x : Job s H) : Section d s H where
  base := S.base
  length := S.length
  n := x.n
  B := x.B
  U := x.U
  factor := x.factor
  nonabelian := x.nonabelian
  source := x.source
  kernel := x.kernel
  a := x.a

variable (x : Section d s H)

abbrev orbits := x.factor.orbits x.source
abbrev children := x.orbits.layer.children x.a
abbrev acting := x.orbits.action.stabilizer x.a
abbrev degree := x.children.points.length
abbrev action := x.children.action
abbrev D := x.U.subgroupOf x.acting

def origin : Fin x.degree := ⟨0,x.orbits.layer.positive x.a⟩

abbrev L := x.action.stabilizer x.origin
abbrev pairs := Pair.group x.D x.L

theorem inside_parent : x.U ≤ x.acting := by
  intro g hg
  exact (x.orbits.action.ker_iff_fixed g).mp (x.orbits.kernel hg) x.a

theorem transitive_upper : ∀ j, ∃ g ∈ x.D, x.action.act x.origin g = j := by
  intro j
  obtain ⟨g,hg,he⟩ := (x.orbits.child_iff x.a _).mp (x.orbits.layer.parent_at x.a j)
  refine ⟨⟨g,x.inside_parent hg⟩,hg,?_⟩
  apply x.children.injective
  rw [show x.action = _ from rfl,x.children.equivariant]
  exact he

theorem transitive : ∀ j, ∃ g, x.action.act x.origin g = j := by
  intro j
  obtain ⟨g,_,he⟩ := x.transitive_upper j
  exact ⟨g,he⟩

def upperGens : List x.D :=
  (inside x.U x.factor.upper x.factor.high).map
    (Subgroup.subgroupOfEquivOfLe x.inside_parent).symm.toMonoidHom

theorem upper_generated : listGroup x.upperGens = ⊤ := by
  rw [upperGens,listGroup_map,inside_generates,Subgroup.map_top_of_surjective _
    (Subgroup.subgroupOfEquivOfLe x.inside_parent).symm.surjective]

theorem upper_length : x.upperGens.length ≤ s ^ 2 := by
  rw [upperGens,List.length_map,inside,List.length_map,List.length_attach]
  exact x.factor.upper_length

def parentBase := (Scope.stabilizer x.base x.orbits.action x.a).base

def rowBase := (Scope.stabilizer x.parentBase x.action x.origin).base

def extension : Extension d x.acting x.pairs where
  gens := Pair.generators x.D x.L x.upperGens x.rowBase.gens
  generated := Pair.generated x.D x.L _ _ x.upper_generated x.rowBase.generated
  classBound := (Wreath.product_class x.parentBase.classBound x.parentBase.classBound).subgroup _
  first := Pair.first x.D x.L
  onto := Pair.onto x.D x.action x.origin x.transitive_upper

theorem extension_length : x.extension.gens.length ≤ s ^ 2 + s ^ 2 := by
  rw [extension,Pair.length]
  exact Nat.add_le_add x.upper_length (Scope.stabilizer x.parentBase x.action x.origin).length

abbrev Labels := Labelling x.extension x.action x.origin

end Section

end GI.Tables.Fixed.Joint
