module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.Stages
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Calls

@[expose] public section

/-!
# Restricting the ambient intersection to the original group

Every solution is in the image of the original inclusion. The same
is true of its representative and each generator, so the physical
permutations agree before and after recovery.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.Position GI.Faithful GI.RAM.ShortRead

open GI.FiniteAlgebra.Transport

variable {L H : Type} [Group L] [Group H] {n : ℕ} (u : H →* Perm n)
    (η : L →* H) (r : H → L) (q : GeneratorCoset L)

theorem issueWord : Pullback.coset (u.comp η) q = Pullback.coset u (q.project η) := by
  simp only [Pullback.coset,GeneratorCoset.project,List.map_map]
  rfl

private theorem lifted (hr : Function.LeftInverse r η)
    (a : Option (GeneratorCoset H)) (ha : answers a ⊆ Set.range η) :
    Pullback.reply u a = Pullback.reply (u.comp η) (Coupling.pull r a) := by
  cases a with
  | none => rfl
  | some b =>
    obtain ⟨_,_,sub,_⟩ := lift_coset_inside_image η _ _ ha
    have same (z : H) (h : z ∈ Set.range η) : u z = (u.comp η) (r z) := by
      obtain ⟨x,rfl⟩ := h
      rw [hr x]
      rfl
    simp only [Pullback.reply,Coupling.pull,Option.map_some,GeneratorCoset.lift,
      GeneratorCoset.project,List.append_nil,List.map_map]
    refine congrArg (fun c => (Payload.cosetCodec n).option.put (some c)) ?_
    exact congrArg₂ GeneratorCoset.mk
      (List.map_congr_left fun _ h => same _ (sub (Subgroup.subset_closure h)))
      (same b.rep (ha (mem_rightSet_self _ _)))

theorem recoverWord (hr : Function.LeftInverse r η)
    (f : ∀ p : Coupling.Pair H, p.Reply) (c : GeneratorCoset H) :
    Pullback.reply u (f (Coupling.issue η q c)).answer =
      Pullback.reply (u.comp η) (Coupling.pull r (f (Coupling.issue η q c)).answer) := by
  apply lifted u η r hr
  have hs := (f (Coupling.issue η q c)).sound
  change _ = (q.project η).solutions ∩ c.solutions at hs
  rw [hs,GeneratorCoset.project_correct]
  exact fun _ h => Set.image_subset_range η _ h.1

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join
