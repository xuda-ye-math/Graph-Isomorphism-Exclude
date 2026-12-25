module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Edge
public import GITheory.Abelian.Preliminary.Charges

@[expose] public section

/-!
# The preliminary task as a mixed size state

The full cover and the active slot width are recorded separately.
The top and local order budgets refer to denoted groups. The state
depends only on the input family, not on an adaptive reply.
-/

noncomputable section

namespace GI.Abelian.Preliminary

open GI.Tasks GI.Height GI.Faithful.Ordinary.Frame

variable {I : Type*} [Fintype I] (K : I → Type) [∀ i, Group (K i)] [∀ i, Finite (K i)]

def localBits := Finset.univ.sup fun i => Nat.clog 2 (Nat.card (K i))

def state (v : I → ℕ) (Q : Type*) [Finite Q] (width cover topDomain : ℕ) : Mixed.State where
  label := label K
  mass := total v
  width := width
  cover := cover
  topDomain := topDomain
  topLog := Nat.clog 2 (Nat.card Q)
  localLog := localBits K

omit [∀ i, Group (K i)] [∀ i, Finite (K i)] in
theorem bits_le (i : I) : Nat.clog 2 (Nat.card (K i)) ≤ localBits K :=
  Finset.le_sup (f := fun j => Nat.clog 2 (Nat.card (K j))) (Finset.mem_univ i)

theorem card_section {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    (hs : IsSection G H) : Nat.card H ≤ Nat.card G := by
  obtain ⟨L,u,hu⟩ := hs
  exact (Nat.card_le_card_of_surjective _ hu).trans L.card_le_card_group

variable {K} {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal]

theorem section_bits {H : Type} [Group H] [Finite H] (i : I)
    (hs : IsSection (K i ⧸ E i) H) :
    Nat.clog 2 (Nat.card H) ≤ localBits K :=
  (Nat.clog_mono_right _ ((card_section hs).trans
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)))).trans (bits_le K i)

theorem localBits_le {J : Type*} [Fintype J]
    (L : J → Type) [∀ i, Group (L i)] [∀ i, Finite (L i)]
    (hs : ∀ j, Nontrivial (L j) → ∃ k, IsSection (K k ⧸ E k) (L j)) :
    localBits L ≤ localBits K := by
  apply Finset.sup_le
  intro j _
  rcases subsingleton_or_nontrivial (L j) with _ | hn
  · simp [Nat.card_unique]
  obtain ⟨i,hi⟩ := hs j hn
  exact section_bits i hi

end GI.Abelian.Preliminary
