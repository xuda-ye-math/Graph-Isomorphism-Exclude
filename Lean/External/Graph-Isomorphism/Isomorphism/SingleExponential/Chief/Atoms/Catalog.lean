module

public import Isomorphism.SingleExponential.Chief.Atoms.Fixes

@[expose] public section

/-!
# Ordered small-slot catalogs from bounded transversals
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief.AtomRow

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule
attribute [local irreducible] GI.Vector.Affine.Frame.Chief.letterCount

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}
    (z : C.AtomRow)

variable (a : z.Small) (ha : C.needsLetters a.val)

abbrev marked := fixes (C.letterPerm a.val z.main ha) (z.sets a.val ha)

def markedTest (g : C.slotFix a.val) : Bool :=
  decide (Perm.sign (C.letterPerm a.val z.main ha g) = 1 ∧
    ∀ x ∈ letters (z.sets a.val ha), C.letterPerm a.val z.main ha g x = x)

theorem markedTest_spec (g : C.slotFix a.val) :
    z.markedTest a ha g = true ↔ g ∈ z.marked a ha := decide_eq_true_iff

theorem marked_bound : (z.marked a ha).index ≤ 2 * (adaptive d N.dimension).P := by
  refine (fixes_index _ _).trans (Nat.mul_le_mul_left _ ?_)
  let s := adaptive d N.dimension
  have hn : Fintype.card (C.lettersOf a.val z.main ha) ≤ 2 ^ s.r := by
    rw [Fintype.card_fin]
    exact (C.letterSize a.val z.main ha).2.trans ((adaptive_ge d N.dimension).trans
      ((Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide) _)))
  have hu : (letters (z.sets a.val ha)).card ≤ s.r :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((z.small_test a ha).trans (Nat.le_pow_clog (by decide) _))
  refine (Nat.pow_le_pow_left hn _).trans ?_
  rw [← Nat.pow_mul,Scales.P,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hu)

abbrev markedWords :=
  tails (z.marked a ha) (z.markedTest a ha) (z.markedTest_spec a ha)
    (C.activeGenerators a.val) (2 * (adaptive d N.dimension).P)

theorem marked_one (g : C.slotFix a.val) (hg : g ∈ z.marked a ha) :
    z.smallToken a g = some 1 := by
  have read (k : C.slotFix a.val) (hk : k ∈ z.marked a ha) :
      z.token a.val ha k = some 1 := by
    let t : stabilizer (z.sets a.val ha) (z.ambient a.val ha) :=
      ⟨_,fix_stabilizer _ _ _ hk⟩
    exact (z.token_spec a.val ha k 1).mpr ⟨t,rfl,(ker_iff _ _ _).mpr hk⟩
  exact ((z.smallToken_same a g 1 ha).mpr ((read g hg).trans
    (read 1 (z.marked a ha).one_mem).symm)).trans (z.smallToken_one a)

theorem marked_full (x : z.SlotValue a) :
    x ∈ (z.markedWords a ha).filterMap (z.smallToken a) := by
  obtain ⟨g,_,hg⟩ := List.mem_filterMap.mp ((z.catalog a).full x)
  obtain ⟨r,hr,he⟩ := (tails_spec _ (z.markedTest a ha) (z.markedTest_spec a ha) _ _
    (C.activeGenerators_top a.val) (z.marked_bound a ha)).2 g
  have hr' := z.smallToken_mul a (z.marked_one a ha _ ((z.marked a ha).inv_mem he)) hg
  rw [mul_inv_rev,inv_inv,inv_mul_cancel_right,one_mul] at hr'
  exact List.mem_filterMap.mpr ⟨r,hr,hr'⟩

def shortWords : List (C.slotFix a.val) :=
  if h : C.needsLetters a.val then z.markedWords a h else C.activeRepresentatives a.val

theorem shortWords_marked (h : C.needsLetters a.val) :
    z.shortWords a = z.markedWords a h := dite_eq_left h

theorem shortWords_plain (h : ¬ C.needsLetters a.val) :
    z.shortWords a = C.activeRepresentatives a.val := dite_eq_right h

def shortCatalog : FirstToken.Catalog (C.slotFix a.val) (z.SlotValue a) where
  words := z.shortWords a
  token := z.smallToken a
  full x := by
    by_cases h : C.needsLetters a.val
    · rw [z.shortWords_marked a h]
      exact z.marked_full a h x
    rw [z.shortWords_plain a h]
    exact (z.catalog a).full x

abbrev shortPreimage (x : z.SlotValue a) := (z.shortCatalog a).representative x

theorem shortPreimage_eq (x : z.SlotValue a) :
    z.smallToken a (z.shortPreimage a x) = some x :=
  (z.shortCatalog a).representative_read x

abbrev shortRoster := (z.shortWords a).filterMap (z.smallToken a)

theorem shortRoster_full (x : z.SlotValue a) : x ∈ z.shortRoster a :=
  (z.shortCatalog a).full x

abbrev shortItems := (z.shortRoster a).dedup

theorem shortItems_full (x : z.SlotValue a) : x ∈ z.shortItems a :=
  List.mem_dedup.mpr (z.shortRoster_full a x)

theorem shortItems_distinct : (z.shortItems a).Nodup := List.nodup_dedup _

end GI.Vector.Affine.Frame.Chief.AtomRow
