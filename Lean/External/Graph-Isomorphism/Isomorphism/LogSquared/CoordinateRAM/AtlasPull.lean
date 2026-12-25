module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Replies
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIReduce.Algebra.Finite.Transport.Result

@[expose] public section

/-! # Recover the input action from projected chart replies -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead.Pullback GI.FiniteAlgebra.Dispatch

theorem reply_one {m : ℕ} {G H : Type} [Group G] [Group H]
    (u : G →* Perm m) (f : H →* G) (z : Option (GeneratorCoset H)) :
    Solvable.reply u (Result.shift f 1 z) = Solvable.reply (u.comp f) z := by
  cases z with
  | none => rfl
  | some z =>
    change Meet.tag (some ⟨(z.generators.map f).map u, u (f z.rep * 1)⟩) =
      Meet.tag (some ⟨z.generators.map (u.comp f), u (f z.rep)⟩)
    rw [mul_one,List.map_map]
    rfl

variable {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    {m n : α → ℕ} (u : ∀ i, G i →* Perm (m i)) (v : ∀ i, H i →* Perm (n i))

theorem identityCoset (s : ∀ i, List (G i)) (hm : Num Γ m)
    (hs : PermList Γ (fun i => (s i).map (u i))) :
    Word Γ (fun i => coset (u i) ⟨s i,1⟩) := by
  apply (Word.append hs (Scan.Table.identity hm)).congr
  intro i
  simp only [coset,Payload.cosetCodec,Codec.pair,Codec.via,GeneratorCoset.project,map_one]

theorem pullChart (hu : ∀ i, Function.Injective (u i)) (hv : ∀ i, Function.Injective (v i))
    (f : ∀ i, G i →* H i) (s : ∀ i, List (G i)) (b : ∀ i, Option (GeneratorCoset (H i)))
    (hm : Num Γ m) (hn : Num Γ n)
    (hs : PermList Γ (fun i => (s i).map (u i)))
    (ht : PermList Γ (fun i => (s i).map ((v i).comp (f i))))
    (hb : Word Γ (fun i => Solvable.reply (v i) (b i))) :
    Word Γ (fun i => Solvable.reply (u i)
      ((Lifts.compute (u i) (v i) (hu i) (hv i) (f i) (s i)).pullAnswer 1 (b i))) :=
  GI.Quartic.Large.Linear.Jobs.ChartRAM.Replies.pullAnswer u v hu hv hm hn f
    (fun i => ⟨s i,1⟩) b (identityCoset u s hm hs)
    (identityCoset (fun i => (v i).comp (f i)) s hn ht) hb

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
