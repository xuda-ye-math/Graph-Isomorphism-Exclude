module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutSections

@[expose] public section

/-! # Merge only the reached cut sections of a short cell -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

namespace CutRow
variable {b : α → CutRow}

section
variable (v : CutRow)

abbrev Reply := Option (GeneratorCoset v.a.fixedGroup)
abbrev Computation := GeneratorCoset v.a.fixedGroup → v.Reply

theorem raw (zs : List v.Reply) :
    Listed.Merge.raw v.a.points.length
      (Codec.nat.put zs.length ++ zs.flatMap (Solvable.reply v.f)) =
      Solvable.reply v.f (GeneratorCoset.merge zs) := by
  have inj : Function.Injective v.f := v.a.upper_injective.comp v.a.fixedGroup.subtype_injective
  let R : Numbered v.a.points.length v.a.points.length v.a.fixedGroup :=
    { action := v.f
      injective := inj
      gens := v.s
      generated := v.generated
      classBound := GI.GammaHat.of_injective _ inj (GI.GammaHat.perm (by simp)) }
  have eq := Listed.Merge.raw_eq R zs
  rw [Listed.Merge.stream_eq] at eq
  exact eq

end

variable (j : ∀ i, (b i).a.ShortRow (b i).r) (run : ∀ i, (b i).Computation)

def ReadsSection (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ q : ∀ i, GeneratorCoset (b (e i)).a.fixedGroup,
      (∀ i, q i ∈ (b (e i)).branches (j (e i))) →
      Word Δ (fun i => Pullback.coset (b (e i)).f (q i)) →
      Word Δ (fun i => Solvable.reply (b (e i)).f (run (e i) (q i)))

private theorem ordered {G : α → Type} [∀ i, Group (G i)] {m : α → ℕ}
    (f : ∀ i, G i →* Perm (m i)) (l : ∀ i, List (GeneratorCoset (G i)))
    (s : ∀ i, GeneratorCoset (G i) → Option (GeneratorCoset (G i)))
    (raw : ∀ i (zs : List (Option (GeneratorCoset (G i)))),
      Listed.Merge.raw (m i) (Codec.nat.put zs.length ++ zs.flatMap (Solvable.reply (f i))) =
        Solvable.reply (f i) (GeneratorCoset.merge zs))
    (hm : Num Γ m) (hl : Archive.Visible Γ (fun i => Pullback.coset (f i)) l)
    (read : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ q : ∀ i, GeneratorCoset (G (e i)), (∀ i, q i ∈ l (e i)) →
        Word Δ (fun i => Pullback.coset (f (e i)) (q i)) →
        Word Δ (fun i => Solvable.reply (f (e i)) (s (e i) (q i)))) :
    Word Γ (fun i => Solvable.reply (f i) (GeneratorCoset.merge ((l i).map (s i)))) := by
  have inc : Inclusion Γ (Γ.bindFin fun i => (l i).length) Sigma.fst :=
    ⟨some, fun _ _ => rfl⟩
  exact rowMerge f raw l s hm hl.count (read inc (fun z => (l z.1).get z.2)
    (fun _ => List.get_mem _ _) hl.entries)

theorem ScanCut.merge (h : ScanCut Γ b)
    (u : LightMask Γ (fun i => (b i).a) (fun i => (j i).val))
    (read : ReadsSection j run Γ) :
    Word Γ (fun i => Solvable.reply (b i).f
      (GeneratorCoset.merge (((b i).branches (j i)).map (run i)))) :=
  ordered (fun i => (b i).f) (fun i => (b i).branches (j i)) run
    (fun i => (b i).raw) h.names.total (h.branches j u) read

end CutRow

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
