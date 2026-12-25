module

public import GIReduce.Bound.Height.Normalize.Swap

@[expose] public section

/-!
# Normalizing a nonempty paired coset by its representative

The second homogeneous projection determines a common subgroup
of the ambient independent hull. Every homogeneous pair has
equal actions when the input satisfies the shifted comparison.
Thus the first projection gives the same subgroup.
-/

namespace GI.Faithful.Linked.Presented.Side

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)

theorem hull_le : A.projection.hull ≤ x.P.hull := by
  intro p hp i
  obtain ⟨a,ht,he⟩ := hp i
  exact ⟨a.val,ht,he⟩

def ambientHull : A.projection.hull →* x.P.hull := Subgroup.inclusion A.hull_le

def rightMap : A.Product B →* x.P.hull :=
  B.ambientHull.comp (MonoidHom.snd _ _)

def leftMap : A.Product B →* x.P.hull :=
  A.ambientHull.comp (MonoidHom.fst _ _)

variable (z : GeneratorCoset (A.Product B))

def normalized : x.Common where
  group := (listGroup z.generators).map (A.rightMap B)
  generators := z.generators.map (A.rightMap B)
  generated := listGroup_map _ _

theorem common_length : (A.normalized B z).generators.length = z.generators.length :=
  List.length_map _

theorem common_right : (A.normalized B z).Inside B := by
  rintro ⟨_,g,_,rfl⟩
  exact g.2.property

variable (u : Perm n) (hz : z.solutions ⊆ A.equality B u)

include hz

theorem representative : z.rep ∈ A.equality B u := hz (mem_rightSet_self _ _)

theorem homogeneous (b : A.Product B) (hb : b ∈ listGroup z.generators) :
    A.leftMap B b = A.rightMap B b := by
  have ha := A.representative B z u hz
  have hm := hz (show b*z.rep ∈ z.solutions from (mul_mem_rightSet _ _ _).mpr hb)
  apply Subtype.ext
  apply Prod.ext
  · have he : A.projection.read (b.1*z.rep.1) = B.projection.read (b.2*z.rep.2) := hm.1
    rw [map_mul,map_mul,ha.1] at he
    exact mul_right_cancel he
  have he : A.projection.value (b.1*z.rep.1) = B.projection.value (b.2*z.rep.2)*u := hm.2
  rw [map_mul,map_mul,ha.2,mul_assoc] at he
  exact mul_right_cancel he

theorem common_left : (A.normalized B z).Inside A := by
  rintro ⟨_,g,hg,rfl⟩
  change (A.rightMap B g).val ∈ A.projection.hull
  rw [← A.homogeneous B z u hz g hg]
  exact g.1.property

theorem common_eq : (A.normalized B z).group = (listGroup z.generators).map (A.leftMap B) := by
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,hg,A.homogeneous B z u hz g hg⟩
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨g,hg,(A.homogeneous B z u hz g hg).symm⟩

end GI.Faithful.Linked.Presented.Side
