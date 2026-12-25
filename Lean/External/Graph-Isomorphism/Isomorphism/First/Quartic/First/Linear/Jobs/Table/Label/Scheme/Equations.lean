module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Scheme.Size

@[expose] public section

/-!
# Local equations for the profile tree

Once the active points fit in one cluster, a further restriction
cannot add a new occupied cluster or increase the active count.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Plan

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Tables GI.Tables.Label GI.Tables.Fixed
open GI.Faithful (Numbered)
open GI.RAM.First.Labels

namespace Parcel

variable {F : FrameInfo} (x : Parcel F)

theorem fixed_single (hm : x.M ≤ F.ρ.atPoints x.A) (hs : x.A.card = 1) :
    profile F.S.base (x.fixedPlan hm) = pointWord (Subset.Domain.single x.A hs).val := by
  rw [fixedPlan,Label.Input.fixed,dite_eq_left hs]
  rfl

theorem cluster_single (hs : x.A.card = 1) :
    profile F.S.base x.clusterPlan = pointWord (Subset.Domain.single x.A hs).val := by
  have he : (x.A.image F.P.parent).card ≤ 1 := Finset.card_image_le.trans hs.le
  rw [clusterPlan,Label.Input.clustersOn,dite_eq_left he]
  exact Rule.single F.mode F.S F.h F.hu x.z x.ha x.sub he hs

theorem pointBound (hc : x.occupied.card ≤ 1) (ht : x.A.card ≤ F.threshold) :
    2 ^ x.A.card ≤ F.W :=
  (Nat.pow_le_pow_right (by decide) (Rule.small F.mode x.ha x.sub hc ht)).trans F.hu

theorem points_eq (hc : x.occupied.card ≤ 1) (ht : x.A.card ≤ F.threshold) :
    x.clusterPlan = (x.z.points F.S F.P F.h x.ha (x.pointBound hc ht)).plan := by
  have hs : (x.A.image F.P.parent).card ≤ 1 := hc
  rw [clusterPlan,Label.Input.clustersOn,dite_eq_left hs]
  exact Rule.points F.mode F.S F.h F.hu x.z x.ha x.sub hs ht

theorem listed_eq (hc : x.occupied.card ≤ 1) (ha : 2 ≤ x.A.card)
    (ht : ¬x.A.card ≤ F.threshold) :
    profile F.S.base x.clusterPlan = x.refineTag (x.tupleCap hc ht) ++
      profile F.S.base ((x.localPart hc ht).fixedPlan (x.locked hc ht)) := by
  have hs : (x.A.image F.P.parent).card ≤ 1 := hc
  rw [clusterPlan,Label.Input.clustersOn,dite_eq_left hs]
  exact Rule.listed F.mode F.S F.h F.hu x.z x.ha x.sub hs ht ha

theorem occupied_sub {y : Parcel F} (h : y.A ⊆ x.A) :
    y.occupied.card ≤ x.occupied.card :=
  Finset.card_le_card (Finset.image_subset_image h)

end Parcel

theorem WorkItem.single (j : WorkItem) (hs : j.part.A.card = 1) :
    j.answer = pointWord (Subset.Domain.single j.part.A hs).val := by
  unfold answer
  split
  · exact j.part.fixed_single _ hs
  · exact j.part.cluster_single hs


end GI.Quartic.TableRAM.Primitive.Labelled.Plan

