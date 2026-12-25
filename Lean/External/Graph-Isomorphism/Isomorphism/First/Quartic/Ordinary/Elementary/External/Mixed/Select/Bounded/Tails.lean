module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Bounded.Scan
public import GITheory.Bound.Layers.Lift

@[expose] public section

/-!
# Lifting the capped image list to the source group

The orbit in the image is searched with the same letters and the same
comparison relation as the orbit of kernel cosets upstairs. The stop
test uses the exact lengths, including when the search is over budget.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

namespace Bounded

open GI.Sift GI.Tables.Bounded

section

variable {G H X Y : Type} [Group G] [Group H] [DecidableEq X] [DecidableEq Y]
    (ρ : RightAction G X) (x : X) (σ : RightAction H Y) (y : Y)
    (f : G →* H) (same : ∀ a b, ρ.act x a = ρ.act x b ↔ σ.act y (f a) = σ.act y (f b))

include same

theorem prune_images (l : List G) :
    (prune ρ x l).map f = prune σ y (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [prune,List.map_cons,List.map_cons,prune,← ih,List.filter_map]
    simp only [Function.comp_def,ne_eq,← same]

theorem search_images (s : List G) (cap k : ℕ) (l : List G) :
    Option.map (List.map f) (search ρ x s cap k l) =
      search σ y (s.map f) cap k (l.map f) := by
  have ht : ∀ R : List G, (expandOnce ρ x s R).map f =
      expandOnce σ y (s.map f) (R.map f) := by
    intro R
    rw [expandOnce,expandOnce,prune_images ρ x σ y f same,Sift.expand_map]
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    simp only [search,← ht,List.length_map]
    split
    · rfl
    split
    · exact ih _
    rfl

end

theorem tails_images {G H : Type} [Group G] [Group H] (f : G →* H)
    (a : G → Bool) (ha : ∀ g, a g ↔ g ∈ f.ker)
    (b : H → Bool) (hb : ∀ h, b h ↔ h ∈ (⊥ : Subgroup H)) (s : List G) (cap : ℕ) :
    (tails f.ker a ha s cap).map f = tails ⊥ b hb (s.map f) cap := by
  let _ := cosetEq f.ker a ha
  let _ := cosetEq ⊥ b hb
  have eq := search_images (cosets f.ker) (QuotientGroup.mk 1)
    (cosets ⊥) (QuotientGroup.mk 1) f (fun a b => by
      rw [cosets_iff,cosets_iff,MonoidHom.mem_ker,Subgroup.mem_bot,map_mul,map_inv])
    s cap cap [1]
  simp only [List.map_cons,List.map_nil,map_one] at eq
  simp only [tails,representatives]
  rw [← eq]
  cases search (cosets f.ker) (QuotientGroup.mk 1) s cap cap [1] <;> rfl

end Bounded
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

