module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Presentation
public import GIReduce.Position.Batches.SubgroupScan

@[expose] public section

/-!
# Generators for the actual low-index branch

Use the explicit membership test both to enumerate cosets and to compute
Schreier generators. The cap used by the algorithm depends only on the
number of large slots. The dimension enters only in the bound.
-/

namespace GI.Vector.Source.Atoms

open Equiv GI.FiniteAlgebra.Transport GI.Position.Batches
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

variable {H I : Type} [Group H] [Finite H] [Fintype I] [DecidableEq I]
    {Ω : I → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)]
    (B : ∀ i, Fin 4 → Finset (Ω i)) (J : ∀ i, Subgroup (Perm (Ω i)))
    (f : H →* Perm I) (p : ∀ i, f.ker →* formal (B i) (J i))
    (s : List H) (hs : listGroup s = ⊤)

def branchCap (I : Type) [Fintype I] := (Fintype.card I).factorial * 2 ^ (70 * Fintype.card I)

def branchTails : List H :=
  tails (branch B J f p) (chosen B J f p) (chosen_iff B J f p) s (branchCap I)

include hs in
theorem branchTails_spec : (branchTails B J f p s).length ≤ branchCap I ∧
    Covers (branch B J f p) (branchTails B J f p s) :=
  tails_spec _ _ _ _ _ hs (branch_index B J f p)

def branchGens : List (branch B J f p) :=
  asMembers _ (smallGenerators (branch B J f p) (chosen B J f p)
    (chosen_iff B J f p) s (branchCap I))
    (smallGenerators_spec _ _ _ _ _ hs (branch_index B J f p)).1

theorem branchGens_top : listGroup (branchGens B J f p s hs) = ⊤ := asMembers_generated _ _ _

theorem branchGens_length :
    (branchGens B J f p s hs).length ≤ branchCap I * (2 * s.length) := by
  simp only [branchGens,asMembers,List.length_map,List.length_attach]
  exact (smallGenerators_spec _ _ _ _ _ hs (branch_index B J f p)).2

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem branchCap_bound {d m : ℕ} {h : I → ℕ} (hl : 2 ^ Fintype.card I ≤ m ^ 2)
    (hlarge : ∀ i, (adaptive d m).d+2 < 2 ^ (letters (B i)).card)
    (hb : ∀ i j, 2 ^ (B i j).card ≤ h i ^ 32) (hh : ∏ i, h i ≤ m) :
    branchCap I ≤ m ^ 838 :=
  large_fee hl (large_count B hlarge hb hh) (adaptive_log_fifth d m)

end GI.Vector.Source.Atoms
