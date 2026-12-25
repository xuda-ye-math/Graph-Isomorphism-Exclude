module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Numbered
public import GIReduce.Abelian.Preliminary.Cover.Pull

@[expose] public section

/-!
# Lifting a comparison into the original chart

The first saturated coset contains the full inverse image of each
projected solution. Lifting inside that coset therefore recovers
exactly the requested intersection with no implicit ambient list.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Match

open Subgroup Function GI.Faithful GI.Faithful.Linked GI.Service
open GI.Abelian.Preliminary.Cover GI.FiniteAlgebra.Transport

variable {H P : Type} [Group H] [Group P] (f : H →* P)
    (N : List H) (S T : GeneratorCoset H)

theorem lifted (L : Lifts f (listGroup (saturate N S).generators)) (a : Answer P)
    (hN : listGroup N = f.ker) (ha : values a = f '' S.solutions ∩ f '' T.solutions) :
    (question N S T).Correct (L.pullAnswer S.rep a) := by
  have h : values a ⊆ f '' (saturate N S).solutions := by
    rw [ha,saturate_exact f N S hN,Set.image_preimage_eq_of_subset (Set.image_subset_range _ _)]
    exact Set.inter_subset_left
  change values (L.pullAnswer S.rep a) = (saturate N S).solutions ∩ (saturate N T).solutions
  rw [show values (L.pullAnswer S.rep a) =
      (saturate N S).solutions ∩ f ⁻¹' values a from L.pullAnswer_exact S.rep a h,
    saturate_exact f N S hN,saturate_exact f N T hN,ha,Set.preimage_inter]
  ext x
  exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩

namespace Motion

variable {G Q I : Type} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {E : ∀ i, Subgroup (K i)}
    {k w d s n : ℕ} {u : I ≃ Fin k} (D : Motion π e E u w)
    (V : Domain H (Fin n)) (U : Numbered d s Q) (q : H →* G)
    {X : Subgroup Q} (hS : (side q S).map π = X) (hT : (side q T).map π = X)

def recover (a : Answer ((D.panel hS).Pairs (D.panel hT))) : Answer H :=
  let L := Lifts.compute V.ρ.toPerm (board U (k*w)) V.faithful (board_faithful U _)
    (D.image.comp q) (saturate N S).generators
  L.pullAnswer S.rep (a.map (GeneratorCoset.project (D.readLeft hS hT)))

theorem recover_exact (a : Answer ((D.panel hS).Pairs (D.panel hT)))
    (hN : listGroup N = (D.image.comp q).ker) (hs : S.rep = 1) (hz : π (q T.rep) = 1)
    (ha : values a = ((D.panel hS).twin (D.panel hT)).equalizer 1 (D.marks (q T.rep))⁻¹) :
    (question N S T).Correct (D.recover N S T V U q hS hT a) := by
  apply lifted (D.image.comp q) N S T _ _ hN
  refine (projected_solutions (D.readLeft hS hT) a).trans ?_
  rw [show (GeneratorCoset.interpret a).solutions = _ from ha]
  exact D.projected q S T hs hz hS hT

end Motion
end GI.Abelian.Preliminary.Match
