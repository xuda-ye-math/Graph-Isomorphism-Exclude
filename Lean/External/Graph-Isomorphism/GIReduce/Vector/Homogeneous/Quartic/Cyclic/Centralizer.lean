module

public import GIReduce.Vector.Homogeneous.Quartic.Cyclic.Rows
public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Conjugates

@[expose] public section

/-!
# Computing full preimage lists for centers and centralizers

Equality on the kernel is matrix equality in the input coordinates.
No equality test in the abstract quotient or enumeration of its elements
is required.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Quartic Subgroup

variable {p d u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

@[instance_reducible] def kernelEq : DecidableEq A.top.ker :=
  let _ := N.coords.endomorphisms.decEq
  Function.Injective.decidableEq
    (f := fun g : A.top.ker => (A.linear.left g.val).toLinearMap)
    (fun _ _ he => A.faithful (LinearEquiv.toLinearMap_injective he))

namespace CoreRows

variable {A} {E L : Subgroup A.top.ker} (x : A.CoreRows E)

theorem below {g : N.G} (hg : g ∈ x.gens) : A.denote g ∈ A.top.ker :=
  map_subtype_le E (x.image.le (mem_map_of_mem _ (subset_closure hg)))

def points : List A.top.ker :=
  x.gens.attach.map fun g => ⟨A.denote g.val,x.below g.property⟩

theorem points_generated : listGroup x.points = E := by
  apply Subgroup.map_injective A.top.ker.subtype_injective
  rw [← listGroup_map,← x.image,← listGroup_map]
  congr 1
  rw [points,List.map_map]
  exact List.attach_map_val

theorem points_short : x.points.length ≤ Fintype.card P ^ 2 := by
  rw [points,List.length_map,List.length_attach]
  exact x.short

variable [DecidableEq P]

def central (l : A.CoreRows L) (cap : ℕ)
    (hb : ∀ z ∈ E, Nat.card (Set.range fun y : L => y.val⁻¹*z*y.val) ≤ cap) :
    A.CoreRows (L ⊓ centralizer (E : Set A.top.ker)) := by
  let _ := A.kernelEq
  exact ⟨fixMany N.domain (byConjugation A.denote A.top.ker) cap x.points l.gens,
    centralizer_list A.denote A.top.ker N.domain l.gens x.points L E cap
      l.generated x.points_generated hb,
    fixMany_short _ _ _ _ _ l.short⟩

def centralAll (cap : ℕ)
    (hb : ∀ z ∈ E, Nat.card (Set.range fun y : A.top.ker => y⁻¹*z*y) ≤ cap) :
    A.CoreRows (centralizer (E : Set A.top.ker)) := by
  have ht (z : A.top.ker) (hz : z ∈ E) :
      Nat.card (Set.range fun y : (⊤ : Subgroup A.top.ker) => y.val⁻¹*z*y.val) ≤ cap := by
    have he : (Set.range fun y : (⊤ : Subgroup A.top.ker) => y.val⁻¹*z*y.val) =
        Set.range (fun y : A.top.ker => y⁻¹*z*y) := by
      ext a
      exact ⟨fun ⟨y,hy⟩ => ⟨y.val,hy⟩,fun ⟨y,hy⟩ => ⟨⟨y,mem_top _⟩,hy⟩⟩
    rw [he]
    exact hb z hz
  let l := x.central (roots A) cap ht
  exact ⟨l.gens,by rw [l.generated,top_inf_eq],l.short⟩

end CoreRows

end GI.Vector.Homogeneous.Relative
