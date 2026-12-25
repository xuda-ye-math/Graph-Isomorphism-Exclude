module

public import GIReduce.LogSquared.Tables.Run

@[expose] public section

/-!
# The two local calls of the table algorithm

An interface fixes the request type throughout the recursion. A port
describes how the current base is represented. Pulling it back along
an inclusion changes neither the interface nor the width allowance.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

structure Interface (d : ℕ) where
  Index : Type
  response : Index → Type
  good : ∀ j, response j → Prop
  size : ℕ → ℕ → Index → Prop
  mono : ∀ {b B s j}, b ≤ B → size b s j → size B s j

variable {d B : ℕ} {I : Interface d}

abbrev Solver (I : Interface d) (α : Type) := Query I.response α
abbrev Reply (I : Interface d) := ∀ j, I.response j

def Valid {α : Type} (f : Reply I) (x : Solver I α) :=
  ∀ j ∈ x.requests f, I.good j (f j)

def Budget {α : Type} (B s r : ℕ) (f : Reply I) (x : Solver I α) :=
  (x.requests f).length ≤ r ∧ ∀ j ∈ x.requests f, I.size B s j

variable {G L H : Type} [Group G] [Group L] [Group H] {μ : G →* L}

structure Leaf (I : Interface d) (B s : ℕ) (pre : Prop) (target : Set G) where
  query : Solver I (Answer G)
  compact (f : Reply I) : Compact s (query.run f)
  budget (f : Reply I) : 1 ≤ B → Budget B s 1 f query
  correct (f : Reply I) : pre → Valid f query → Exact (query.run f) target

structure Port (I : Interface d) (B : ℕ) (μ : G →* L) where
  classBound : GammaHat d L
  star {X : Type} [Group X] (i : X →* G) {k s n m : ℕ} (R : Numbered k s X)
    {ρ : RightAction X (Fin n)} {σ : RightAction X (Fin m)}
    (p : Layer ρ σ) (a : Fin m) (c : Cells X n) (u : X) (l : List (σ.stabilizer a))
    (hl : Image.Covers (p.children a).action l) (hw : (p.children a).points.length ≤ B)
    (hf : (μ.comp i).ker ≤ ρ.toPerm.ker) (rels : List X) (hr : listGroup rels = (μ.comp i).ker) :
    Leaf I B s (Rectangle (entries c) ∧ Row.Rows (μ.comp i).ker c)
      (p.table (entries c) a (σ.act a u))
  common {X : Type} [Group X] (i : X →* G) {k s : ℕ} (R : Numbered k s X)
    (rels : List X) (hr : listGroup rels = (μ.comp i).ker) (x y : Answer X) :
    Leaf I B s (Stable (μ.comp i).ker (GeneratorCoset.interpret x).solutions ∧
      Stable (μ.comp i).ker (GeneratorCoset.interpret y).solutions)
      ((GeneratorCoset.interpret x).solutions ∩ (GeneratorCoset.interpret y).solutions)

def Port.pull (P : Port I B μ) (i : H →* G) : Port I B (μ.comp i) where
  classBound := P.classBound
  star j := P.star (i.comp j)
  common j := P.common (i.comp j)

end GI.LogSquared.Star
