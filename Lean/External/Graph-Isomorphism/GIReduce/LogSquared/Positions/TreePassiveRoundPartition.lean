module

public import GIReduce.LogSquared.Positions.TreePassiveRoundWide

@[expose] public section

/-!
# One actual partition of the axes from the scans on their group tables
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    (omitSet : Finset (Index P))
open Subgroup

variable {I : Type} [Fintype I] (A : Named G I) (t : ℕ)
    [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
    (h : Gap A ⊤ t) {r : ℕ} (hw : ∀ i, A.width i ≤ r)

open GI.LogSquared.Models
variable [∀ i, DecidableEq (simpleType P i)] (tables : ∀ i, CoverTable (simpleType P i))
    (b : ℕ)

def discarded (r : ℕ) : Finset (Index P) :=
  Finset.univ.filter fun i => (screenModel (tables i).rows b r).isNone

theorem discarded_iff (i : Index P) :
    i ∈ discarded P tables b r ↔ screenModel (tables i).rows b r = none := by
  simp [discarded]

include main in
theorem discarded_price (i : Index P) (hi : i ∈ discarded P tables b r)
    (hn : ¬ Simple.NaturalAlternating (simpleType P i)) :
    Nat.clog 2 (Nat.card (simpleType P i)) ≤
      dropRate b * ((Nat.clog 2 (r+2))^2 + Movement.axisBits (simpleType P) i) :=
  (drop_price main (tables i).all (tables i).length
    ((discarded_iff P tables b i).mp hi)).resolve_right hn

include hq main h hw in
theorem selected_price [Finite Q] [Group.IsSolvable q.ker] (hr : RadicalFree Q)
    {a : ℕ} (ht : 0 < t) (hradius : r ≤ a*t^8) :
    Nat.clog 2 (retained q P (discarded P tables b r)).index ≤
      indexRate a (dropRate b) * ∑ i, A.width i := by
  classical
  let s := discarded P tables b r
  let alt := s.filter fun i => Simple.NaturalAlternating (simpleType P i)
  have ha : ∀ i : alt, Simple.NaturalAlternating (simpleType P i.val) :=
    fun i => (Finset.mem_filter.mp i.property).2
  let m := fun i : alt => (ha i).choose
  have hm : ∀ i, 5 ≤ m i := fun i => le_trans (by decide : 5 ≤ 7) (ha i).choose_spec.1
  let e := fun i : alt => (ha i).choose_spec.2.some.symm
  refine retained_charge q hq P _ A t main h hw hr ht hradius alt
    (Finset.filter_subset _ _) m hm e ?_
  intro i hi
  obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hi
  exact discarded_price P main tables b i hs fun he => hn (Finset.mem_filter.mpr ⟨hs,he⟩)

end Passive

end Mixed
end GI.LogSquared.Positions
end

