module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Compose
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Basic

@[expose] public section

/-!
# A common table service on subgroups of a vector cover

Answers use the current subgroup. Every short question uses the
original cover and its fixed denominator. The size limit accounts
for the complete input including its compressed cells.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables GI.Bound

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {L : Type} [Group L]

abbrev TablesAt (N : GI.Vector.Affine.Frame.{0,0} p P d) (μ : N.G →* L)
    (n : ℕ) (r : Rates) (limit work calls : ℕ) :=
  ∀ {M : GI.Vector.Affine.Frame.{0,0} p P d} (i : Subframe N μ M), M.Bounds n →
    ∀ t : Tables.Input M.G, Visible (μ.comp i.into) t →
      t.measure (Relative.presentation M) ≤ limit →
      Stage d n r (Relative.presentation N) μ (t.Good (Fintype.card P)) work calls

def TablesAt.restrict {N : GI.Vector.Affine.Frame.{0,0} p P d} {μ : N.G →* L}
    {n s t w c : ℕ} {r : Rates} (T : TablesAt N μ n r t w c) (h : s ≤ t) :
    TablesAt N μ n r s w c :=
  fun i hn v hv hs => T i hn v hv (hs.trans h)

end GI.Vector.Homogeneous.Terminal
