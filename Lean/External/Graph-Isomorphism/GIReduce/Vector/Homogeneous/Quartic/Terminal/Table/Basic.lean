module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Substitute
public import GIReduce.Table.One.Pair

@[expose] public section

/-!
# Compatible tables seen through a quotient

The row action must ignore the invisible subgroup. Each nonempty entry
must contain complete fibers. Internal requests use one block and no
auxiliary group, even when the ambient label exceeds the actual degree.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables

variable {G L : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates}

structure Visible (μ : G →* L) (t : Tables.Input G) : Prop where
  fixed : μ.ker ≤ t.action.toPerm.ker
  stable : ∀ i j b, t.cell i j = some b → μ.ker ≤ listGroup b.generators

def Singles {α : Type} (q : Dialogue d r n G k α) : Prop :=
  ∀ f w, w ∈ q.requests f →
    ∃ (hk : 1 ≤ k) (a b : GeneratorCoset G), w.val = (Pair.request hk a b).overBase

structure Match (r : Rates) (d n : ℕ) (R : Numbered k s G) (μ : G →* L)
    (t : Tables.Input G) where
  body : Dialogue d r n G k (Tables.Answer G)
  valid : Sound (fun z => Projected s μ z.val) body (t.Good s)
  priced : Priced R body
  single : Singles body

end GI.Vector.Homogeneous.Terminal
