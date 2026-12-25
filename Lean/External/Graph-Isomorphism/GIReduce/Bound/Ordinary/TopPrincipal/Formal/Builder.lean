module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Realize
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Retained
public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Model

@[expose] public section

/-!
# From one tensor label to the mixed solver interface

The subgroup and its generators are computed on the original
stabilizer. Regular local lists and retained letters give the faithful
domain. The local sources, letter bound and index bound are carried
to the solver using this same layout.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decomposition.Scheme

open Module Equiv GI.Vector.Source.Atoms GI.Vector.Affine.Frame
open GI.Vector.Affine.Frame.Coordinate
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d a b : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    {A : N.Packing N.initial a b} (z : Selection A)
    {D : Decomposition (N.actionOver F)} (S : D.Scheme)
    (hk : Fintype.card S.family.I ≤ N.dimension^132)
    (i : Fin (Fintype.card S.family.I))

abbrev stabilizerOver := (S.family.chartOver hk).labels.stabilizer i

variable {G Z X τ : Type} [Group G] [Finite G] [DecidableEq G] [Fintype X] [DecidableEq X]
    [DecidableEq τ] [Fintype Z] [DecidableEq Z]
    {Ω : Z → Type} [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]
    (B : ∀ j, Fin 4 → Finset (Ω j)) (J : ∀ j, Subgroup (Perm (Ω j)))
    (hJ : ∀ j, alternatingGroup (Ω j) ≤ J j)
    (f : S.stabilizerOver hk i →* Perm Z) (u : ∀ j, f.ker →* formal (B j) (J j))
    (L : Table G X τ (LetterType B)) (r : L.Shift (S.stabilizerOver hk i))

def mixedLabel (T : Slots F L.layout (S.numberedSlot i))
    (checks : S.checksOver hk i T (branch B J f u) (mixedMap B L J f u hJ r))
    (s : List (S.stabilizerOver hk i)) (hs : listGroup s = ⊤)
    (positions : List (X ⊕ (Σ b, LetterType B b))) (hp : ∀ x, x ∈ positions)
    (hn : positions.Nodup) (localList : ∀ j, List (L.groups j))
    (full : ∀ j g, g ∈ localList j)
    (ht : ∀ x, Nat.card (L.groups (L.kind x)) ≤ 2 ^ adaptiveWidth d N.dimension)
    {n : ℕ} (basis : Basis (Fin n) F (S.family.W (S.family.numbering i)))
    (slot : X ↪ z.family.I)
    (source : ∀ x, IsSection (MulAut (z.family.T (slot x))) (L.groups (L.kind x)))
    {h : Z → ℕ} (hl : 2 ^ Fintype.card Z ≤ N.dimension ^ 2)
    (hlarge : ∀ j, (adaptive d N.dimension).d + 2 < 2 ^ (letters (B j)).card)
    (hb : ∀ j k, 2 ^ (B j k).card ≤ h j ^ 32) (hh : ∏ j, h j ≤ N.dimension) :
    LabelModel A (S.family.actionOver hk i) where
  G := G
  X := X ⊕ (Σ b, LetterType B b)
  colors := τ ⊕ Key B
  layout := L.layout
  K := branch B J f u
  formal := S.formalOver hk i T _ _ checks
    (L.roster (adaptiveWidth d N.dimension) positions hp hn localList full ht)
    (branchGens B J f u s hs) (branchGens_top B J f u s hs) basis
  assign := ⟨z,⟨L.assignment z.family.T slot source⟩⟩
  letters := mixed_letters B L hb hh
  index := (branch_index B J f u).trans (branchCap_bound B hl hlarge hb hh)

end GI.Vector.Coordinates.Decomposition.Scheme
