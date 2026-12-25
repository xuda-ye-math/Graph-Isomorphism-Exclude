module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixFold
public import Isomorphism.LogSquared.CoordinateRAM.NameMerge

@[expose] public section

/-! # Merge candidate lists without requiring a separate input presentation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.RAM.QuarticProjection
open GI.Position.Batches.Coupling GI.Tables.Subset
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

namespace PrefixRead

variable {T : α → Type} [∀ i, Group (T i)] {n : α → ℕ}
    {U : ∀ i, T i →* Perm (n i)} {F : ∀ i, ∀ p : Pair (T i), p.Reply}

/-- The generating list only witnesses the correctness of the raw bit program. -/
theorem raw {H : Type} [Group H] {m : ℕ} (u : H →* Perm m) (hu : Function.Injective u)
    (l : List (Tables.Subset.Result H)) :
    Listed.Merge.raw m (Codec.nat.put l.length ++ l.flatMap (Solvable.reply u)) =
      Solvable.reply u (GeneratorCoset.merge l) := by
  let _ : Finite H := Finite.of_injective u hu
  obtain ⟨g,hg,_⟩ := RightAction.exists_short_generators H
  let R : Numbered m m H :=
    { action := u
      injective := hu
      gens := g
      generated := hg
      classBound := GI.GammaHat.of_injective _ hu (GI.GammaHat.perm (by simp)) }
  have e := Listed.Merge.raw_eq R l
  rw [Listed.Merge.stream_eq] at e
  exact e

theorem Service.unionMap (h : Service Γ U F) {X : α → Type}
    (l : ∀ i, List (X i)) (f : ∀ i, X i → Tables.Subset.Result (T i))
    (count : Num Γ (fun i => (l i).length))
    (items : Word (Γ.bindFin (fun i => (l i).length))
      (fun z => Solvable.reply (U z.1) (f z.1 ((l z.1).get z.2)))) :
    Word Γ (fun i => Solvable.reply (U i) (GeneratorCoset.merge ((l i).map (f i)))) :=
  rowMerge U (fun i => raw (U i) (h.faithful i)) l f h.width count items

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
