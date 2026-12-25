module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Rows
public import GIReduce.Abelian.Preliminary.Cover.Selection
public import GIReduce.Abelian.Heavy.Central.Prepare
public import GIReduce.Abelian.Heavy.Central.Correct

@[expose] public section

/-!
# Preparing one board per selected row

The actual board is read from the result of the heavy computation.
Acceptance is used to prove that this result exists and to identify
the two subgroups it displays on the common permutation cover.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Abelian.Heavy.Compute.Central GI.Faithful Subgroup Function

variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    {n : ℕ} {C : Chart H Q I n} (h : C.Valid q π e)
    {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal] (ha : ∀ i, Heavy.Accept (E i))


def prepareRow (C : Chart H Q I n) (i : I) :=
  prepare (C.view.restrict C.top.ker) C.kernel C.kernel_generated (C.denominator i)

namespace Valid

include h ha in
theorem prepared_row (i : I) :
    ∃ F, C.prepareRow i = some F ∧ F.A = (h.entry i).ker ∧ F.W = (E i).comap (h.entry i) :=
  prepared (C.view.restrict C.top.ker) C.kernel C.kernel_generated (C.denominator i)
    (h.entry_onto i) (h.denominator_eq i) (ha i)

include h ha in
theorem row_present (i : I) : (C.prepareRow i).isSome = true := by
  obtain ⟨F,hF,_⟩ := h.prepared_row ha i
  exact Option.isSome_iff_exists.mpr ⟨F,hF⟩

def board (i : I) : Board C.top.ker (Fin n) :=
  (C.prepareRow i).get (h.row_present ha i)

theorem prepare_eq (i : I) : C.prepareRow i = some (h.board ha i) :=
  (Option.some_get (h.row_present ha i)).symm

theorem board_spec (i : I) :
    (h.board ha i).A = (h.entry i).ker ∧ (h.board ha i).W = (E i).comap (h.entry i) := by
  obtain ⟨F,hF,hA,hW⟩ := h.prepared_row ha i
  rw [Option.some.inj ((h.prepare_eq ha i).symm.trans hF)]
  exact ⟨hA,hW⟩

theorem board_kernel (i : I) :
    (h.board ha i).marked.ker = (centralizer (E i : Set (K i))).comap (h.entry i) := by
  obtain ⟨hA,hW⟩ := h.board_spec ha i
  exact (h.board ha i).centralizer_eq (h.entry_onto i) hA hW (ha i)

end Valid
end GI.Abelian.Preliminary.Cover.Chart

