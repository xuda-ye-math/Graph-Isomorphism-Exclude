module

public import GIReduce.Bound.Ordinary.Rows.Join
public import GIReduce.Bound.Ordinary.Linear.Single

@[expose] public section

/-!
# Reading projected kernel factors

The membership test sifts one representative against the projected
factor generators together with the current denominator. The test
is valid for every representative of the same quotient element.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j) (B : Slice j.base)
    (hb : j.cover.denominator ≤ B.group)

def lower (hb : j.cover.denominator ≤ B.group) : j.cover.denote →* B.cover.denote :=
  j.cover.descend B.cover.project (hb.trans B.cover.ker_project.ge)

theorem lower_project (g : j.cover.group) :
    lower B hb (j.cover.project g) = B.cover.project g := rfl

theorem lower_comp : (lower B hb).comp j.cover.project = B.cover.project := by
  ext g
  rfl

theorem lower_gens (i : Fin F.m) :
    F.imagePart (lower B hb) i = (listGroup (F.coverGens i)).map B.cover.project := by
  rw [imagePart,← F.coverGens_spec i,listGroup_map,Subgroup.map_map]
  rfl

abbrev lowerMember (i : Fin F.m) : DecidablePred (· ∈ F.imagePart (lower B hb) i) :=
  fun y => decidable_of_iff (B.projected (F.coverGens i) y)
    ((B.projected_iff _ _).trans (by rw [F.lower_gens B hb]; rfl))

theorem lower_size (i : Fin F.m) :
    ((F.coverGens i).append B.gens).length ≤ j.measure^2 + j.degree^2 := by
  exact (List.length_append (as := F.coverGens i) (bs := B.gens)).le.trans
    (Nat.add_le_add (F.coverGens_length i) B.length)

theorem lower_contains (U : Slice j.base) (h : U.group ≤ F.kernel) :
    B.factor U ≤ ⨆ i, F.imagePart (lower B hb) i := by
  rw [F.join_images]
  exact Subgroup.map_mono (f := B.cover.project) h

theorem lower_conjugate (g : j.cover.group) (r : Fin F.m) (x : B.cover.denote)
    (hx : x ∈ F.imagePart (lower B hb) r) :
    B.cover.project g * x * (B.cover.project g)⁻¹ ∈
      F.imagePart (lower B hb) (F.slots g r) := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨_,F.conjugate_part g r hy,by rw [map_mul,map_mul,map_inv,lower_project]⟩

end GI.Faithful.Ordinary.Frame
