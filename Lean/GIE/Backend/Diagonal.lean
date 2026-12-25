module

public import GIE.Backend.Tables
public import GIMachine.First.Restrict.Job
public import GIReduce.Table.One.Pair
public import GIE.Backend.Shift

@[expose] public section

/-! # Simultaneous constraints on the original group, including zero constraints -/

noncomputable section
namespace GIE

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Quartic.Inflation
open GI.Faithful GI.FiniteAlgebra.Transport

variable {n v t b : ℕ} {G : Type} [Group G]

def fixedRows (G : Type) [Group G] (n : ℕ) : RightAction G (Fin n) :=
  ⟨fun i _ => i,fun _ => rfl,fun _ _ _ => rfl⟩

namespace Cells

def diag (z : Fin n → Option (GeneratorCoset G)) (i j : Fin n) :=
  if i = j then z i else none

theorem diag_iff (z : Fin n → Option (GeneratorCoset G)) (i j : Fin n) (g : G) :
    g ∈ answers (diag z i j) ↔ i = j ∧ g ∈ answers (z i) := by
  by_cases h : i = j
  · simp [diag,h]
  · simp [diag,h,answers,GeneratorCoset.interpret,CosetAnswer.solutions]

theorem closed (z : Option (GeneratorCoset G)) : TernaryClosed (answers z) := by
  cases z with
  | none => exact fun _ _ _ h => False.elim h
  | some w => exact rightSet_ternary (listGroup w.generators) w.rep

def diagonal (z : Fin n → Option (GeneratorCoset G)) : Cells G n where
  rows := fixedRows G n
  get := diag z
  law := by
    constructor
    · exact fun i j g h => ((diag_iff z i j g).mp h).1
    · intro i i' j j' g h k hg hh hk
      simp only [diag_iff] at hg hh hk ⊢
      obtain ⟨rfl,hg⟩ := hg
      obtain ⟨rfl,hh⟩ := hh
      obtain ⟨rfl,hk⟩ := hk
      exact ⟨rfl,closed _ hg hh hk⟩

theorem diagonal_exact (z : Fin n → Option (GeneratorCoset G)) :
    (diagonal z).solutions = {g | ∀ i, g ∈ answers (z i)} := by
  ext g
  exact forall_congr' fun i => (diag_iff z i i g).trans (and_iff_right rfl)

end Cells

namespace Acting

variable (D : Acting G v t)

def numbered : Numbered t v G :=
  ⟨D.embedding,D.faithful,D.gens,D.generated,D.small⟩

def shorten {X : Set G} (y : Fiber X b) : Fiber X (v*v) where
  answer := Tables.shrink D.numbered y.answer
  exact := (Tables.shrink_exact D.numbered y.answer).trans y.exact
  short z h := (Tables.shrink_compact D.numbered y.answer z h).trans_eq (sq v)

theorem shortened {X : Set G} (y : Fiber X b) :
    Restrict.compactBits (y.answer.map (GeneratorCoset.project D.embedding)) =
      Solvable.reply D.embedding (D.shorten y).answer := by
  exact congrArg (Payload.cosetCodec v).option.put (Restrict.compact_project D.numbered y.answer)

end Acting
end GIE
