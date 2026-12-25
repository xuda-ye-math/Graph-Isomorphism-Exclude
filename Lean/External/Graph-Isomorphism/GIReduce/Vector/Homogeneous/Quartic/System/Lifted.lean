module

public import GIReduce.Vector.Homogeneous.Quartic.System.Socle

@[expose] public section

/-!
# Lifts of the derived subgroup above the residual socle

Add the supplied denominator to the computed image generators before
forming commutators. This restores the full inverse image and permits
the cover to have any extra invisible kernel.
-/

namespace GI.Vector.Homogeneous.Split.Atoms

open GI.Service GI.Quartic Subgroup

variable {G H X C : Type} [Group G] [Group H] [Group C]
    [Fintype X] [DecidableEq X] [DecidableEq H] {d : ℕ}
    (D : Domain H X) (π : H →* G) (hπ : Function.Surjective π)
    (s : List H) (hs : listGroup s = ⊤) (t : List H) (ht : listGroup t = π.ker)
    (hr : RadicalFree G) (hg : GammaHat d G)

def preRows := socleRows D π hπ s hs t ht hr hg ++ t

theorem preRows_eq :
    listGroup (preRows D π hπ s hs t ht hr hg) = (socle G).comap π := by
  rw [preRows,listGroup_append,ht,← comap_map_eq,socleRows_eq]

def liftedRows : List H :=
  let v := preRows D π hπ s hs t ht hr hg
  D.normal s (NormalList.commutators v v)

theorem liftedRows_bound :
    (liftedRows D π hπ s hs t ht hr hg).length ≤ (Fintype.card X)^2 := D.normal_bound _ _

theorem liftedRows_eq :
    listGroup (liftedRows D π hπ s hs t ht hr hg) = liftedSocle π := by
  have : (socle G).Normal := by unfold socle; infer_instance
  have : (listGroup (preRows D π hπ s hs t ht hr hg)).Normal := by
    rw [preRows_eq]
    infer_instance
  unfold liftedRows
  rw [D.normal_eq hs,NormalList.commutators_generate,preRows_eq]
  rfl

omit [Fintype X] [DecidableEq X] [DecidableEq H] in
theorem liftedSocle_map (φ : H →* C) (hφ : Function.Surjective φ) (p : C →* G) :
    (liftedSocle (p.comp φ)).map φ = liftedSocle p := by
  unfold liftedSocle
  rw [map_commutator,← comap_comap,map_comap_eq_self_of_surjective hφ]

end GI.Vector.Homogeneous.Split.Atoms
