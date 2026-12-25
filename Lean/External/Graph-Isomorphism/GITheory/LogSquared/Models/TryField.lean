module

public import GITheory.LogSquared.Models.BuildField

@[expose] public section

/-!
# Running one candidate field with no precomputed group tables
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open PowerCode

variable [DecidableEq T] {u : List T}

abbrev Trial (n : ℕ) := {b : Parameter // b ∈ parameters n}

theorem Trial.fits {n : ℕ} (j : Trial n) : Fits n j.val :=
  (mem_parameters _ _).mp j.property

def tryField (u : List T) (j : Trial u.length) : Option (Tag (Word j.val.p j.val.a) j.val.m) :=
  have : Fact j.val.p.Prime := ⟨j.fits.2.1⟩
  have : NeZero j.val.a := ⟨Nat.ne_of_gt j.fits.2.2.1⟩
  let _ := build j.val.p j.val.a
  selectTag u (elements j.val.p j.val.a) j.val

def Verified (u : List T) (j : Trial u.length) (t : Tag (Word j.val.p j.val.a) j.val.m) : Prop :=
  have : Fact j.val.p.Prime := ⟨j.fits.2.1⟩
  have : NeZero j.val.a := ⟨Nat.ne_of_gt j.fits.2.2.1⟩
  let _ := build j.val.p j.val.a
  Eligible j.val t ∧ Certified u (elements j.val.p j.val.a) j.val t ∧
    Sizes T (Word j.val.p j.val.a) j.val.m

theorem try_sound [Finite T] [Nontrivial T] (hu : ∀ x, x ∈ u)
    (j : Trial u.length) {t} (ht : tryField u j = some t) : Verified u j t := by
  have : Fact j.val.p.Prime := ⟨j.fits.2.1⟩
  have : NeZero j.val.a := ⟨Nat.ne_of_gt j.fits.2.2.1⟩
  let _ := build j.val.p j.val.a
  exact accepted (s := elements j.val.p j.val.a) hu j.property (size _ _) ht

theorem try_complete [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (h : CFSG) (ha : ¬ Simple.NaturalAlternating T)
    (hu : ∀ x, x ∈ u) (hun : u.length = Nat.card T) :
    Cheap T ∨ ∃ j : Trial u.length, ∃ t, tryField u j = some t := by
  rcases any_field h ha hu hun with hc|⟨b,hb,allFields⟩
  · exact .inl hc
  let j : Trial u.length := ⟨b,hb⟩
  have : Fact b.p.Prime := ⟨j.fits.2.1⟩
  have : NeZero b.a := ⟨Nat.ne_of_gt j.fits.2.2.1⟩
  let _ := build b.p b.a
  obtain ⟨_,hl⟩ := allFields (Word b.p b.a) (size _ _)
  exact .inr ⟨j,select_complete (elements b.p b.a) hl⟩

end GI.LogSquared.Models

