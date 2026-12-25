module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Slot
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Product
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Order

@[expose] public section

/-!
# The first-occurrence numbering of the local quotient points
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Order

open GI.Position.Batches GI.Position.Batches.Mixed
open GI.Vector.Coordinates

variable {G H : Type} [Group G] [Group H]

theorem local_roster (f : G →* H) (test : G → Bool)
    (ok : ∀ g, test g = true ↔ g ∈ f.ker) (s : List G) (cap : ℕ) :
    (WordImage.roster f test ok s cap).Nodup := by
  let := cosetEq f.ker test ok
  let ρ := cosets f.ker
  let x : G ⧸ f.ker := QuotientGroup.mk 1
  unfold WordImage.roster WordImage.representatives tails
  change (((Tables.Bounded.representatives ρ x s cap).getD []).map _).Nodup
  cases he : Tables.Bounded.representatives ρ x s cap with
  | none => simp
  | some l =>
    cases cap with
    | zero => contradiction
    | succ k =>
      obtain ⟨_,m,rfl,_⟩ := Tables.Bounded.search_success (n := 0) he (by simp [Sift.stages])
      have hn := Sift.stages_nodup ρ x s m
      apply List.Nodup.of_map (fun a : G ⧸ f.ker => a⁻¹)
      have eq : ρ.act x = (fun g => QuotientGroup.mk' f.ker g⁻¹) :=
        funext fun g => cosets_apply f.ker g
      simpa only [Option.getD_some,List.map_map,Function.comp_def,← map_inv,eq] using hn

theorem products {ι : Type} [DecidableEq ι] (H : ι → Type) [∀ i, Group (H i)]
    (xs : ∀ i, List (H i)) (h : ∀ i, (xs i).Nodup) (i : ι) :
    (LocalProduct.localList H xs i).Nodup :=
  (h i).map (LocalProduct.iso H i).injective

variable {X ι : Type} [Fintype X] [DecidableEq X] [DecidableEq ι]
    (A : GI.Position.Batches.Mixed.Layout G X ι)

omit [DecidableEq X] in
theorem positions (xs : List X) (ls : ∀ i, List (A.locals (A.color i)))
    (hs : xs.Nodup) (hl : ∀ i, (ls i).Nodup) :
    (A.points xs ls).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => (hl i).map ?_,hs.imp ?_⟩
  · intro g h he
    exact Sigma.mk.inj_iff.mp (A.pointsEquiv.symm.injective he) |>.2 |>.eq
  · intro i j h p hi hj
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,_,he⟩ := List.mem_map.mp hj
    exact h (congrArg Sigma.fst (A.pointsEquiv.symm.injective he.symm))
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Order

