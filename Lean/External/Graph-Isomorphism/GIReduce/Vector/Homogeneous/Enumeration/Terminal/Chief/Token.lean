module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Quotients

@[expose] public section

/-!
# Partial readings of stationary words

The local roster filters the stabilizer words before deduplication.
Whenever two readings are defined their product is defined, and the
same reading controls the projected linear action.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

namespace AtomRow

variable (z : C.AtomRow) (i : C.activeSlots) (hi : C.needsLetters i)

theorem token_spec (g : C.slotFix i) (a : formal (z.sets i hi) (z.ambient i hi)) :
    z.token i hi g = some a ↔
      ∃ k : stabilizer (z.sets i hi) (z.ambient i hi),
        C.letterPerm i z.main hi g = k.val ∧ toFormal _ _ k = a := by
  constructor
  · unfold token
    dsimp only
    split
    · exact fun h => ⟨_,rfl,Option.some.inj h⟩
    · intro h
      contradiction
  · rintro ⟨k,h,rfl⟩
    exact z.token_eq i hi g k h

theorem token_mul {g h : C.slotFix i} {a b : formal (z.sets i hi) (z.ambient i hi)}
    (hg : z.token i hi g = some a) (hh : z.token i hi h = some b) :
    z.token i hi (g * h) = some (a * b) := by
  obtain ⟨k,hk,rfl⟩ := (z.token_spec i hi _ _).mp hg
  obtain ⟨l,hl,rfl⟩ := (z.token_spec i hi _ _).mp hh
  exact (z.token_spec i hi _ _).mpr ⟨k * l,by rw [map_mul,hk,hl];rfl,map_mul _ _ _⟩

theorem token_word {g : C.slotFix i} {a : formal (z.sets i hi) (z.ambient i hi)}
    (hg : z.token i hi g = some a) :
    ∃ c : N.powerBase.Kˣ, ∀ v, z.projectAt i (fourth N.powerBase.K ((C.fixedAction i).act g) v) =
      (c : N.powerBase.K) • (z.observed i hi).act a (z.projectAt i v) := by
  obtain ⟨k,hk,rfl⟩ := (z.token_spec i hi _ _).mp hg
  exact z.observed_word i hi g k hk

variable (j : z.Small)

abbrev upAt (g : SlotOrbit.Fix z.split.moving j) :=
  SlotOrbit.up C.activePerm z.group j.val (z.split.atSmall j g)

attribute [local irreducible] GI.Vector.Affine.Frame.Chief.letterCount
set_option maxHeartbeats 700000

structure Reader (H : z.GroupAt j) (A : z.supported j H) where
  token : C.slotFix j.val → Option H.L
  roster : (C.activeRepresentatives j.val).filterMap token = H.roster
  mul : ∀ {g h a b}, token g = some a → token h = some b → token (g * h) = some (a * b)
  read : ∀ g, token (z.upAt j g) = some (H.read g)
  defined : ∀ g, (token g).isSome =
    if h : C.needsLetters j.val then (z.token j.val h g).isSome else true
  same : ∀ g t, token g = token t ↔
    if h : C.needsLetters j.val then z.token j.val h g = z.token j.val h t
    else C.movingAut j.val g = C.movingAut j.val t
  word : ∀ {g a}, token g = some a → ∃ c : N.powerBase.Kˣ, ∀ v,
    z.projectAt j.val (fourth N.powerBase.K ((C.fixedAction j.val).act g) v) =
      (c : N.powerBase.K) • A.val.act a (z.projectAt j.val v)

def transfer {H K : z.GroupAt j} (e : H = K) {A : z.supported j K}
    (r : z.Reader j K A) : z.Reader j H (Eq.mpr (congrArg (z.supported j) e) A) := by
  subst H
  exact r

def reader : z.Reader j (z.smallGroup j) (z.supportAt j) := by
  unfold supportAt
  by_cases h : C.needsLetters j.val
  · simp only [dite_eq_left h]
    refine z.transfer j (z.smallGroup_atomic j h)
      (A := ⟨z.observed j.val h,fun g => z.observed_factor j.val h (z.split.atSmall j g)⟩) ?_
    exact ⟨z.token j.val h,rfl,fun ha hb => z.token_mul j.val h ha hb,
      fun g => z.token_eq j.val h (z.upAt j g) (z.stationary j.val h (z.split.atSmall j g)) rfl,
      (fun _ => by rw [dite_eq_left h]; exact rfl),
      (fun _ _ => by rw [dite_eq_left h]; exact Iff.rfl),
      fun hg => z.token_word j.val h hg⟩
  · simp only [dite_eq_right h]
    refine z.transfer j (z.smallGroup_plain j h)
      (A := ⟨z.intact j.val h,fun g => z.intact_word j.val h (z.upAt j g)⟩) ?_
    refine ⟨fun g => some ((C.movingAut j.val).rangeRestrict g),?_,?_,fun _ => rfl,?_,?_,?_⟩
    · exact congrFun (List.filterMap_eq_map (f := (C.movingAut j.val).rangeRestrict)) _
    · intro g k a b ha hb
      rw [← Option.some.inj ha,← Option.some.inj hb]
      exact congrArg some (map_mul _ _ _)
    · intro g
      rw [dite_eq_right h]
      rfl
    · intro g t
      rw [dite_eq_right h]
      exact ⟨fun e => congrArg (fun k : (C.movingAut j.val).range => k.val) (Option.some.inj e),
        fun e => congrArg some (Subtype.ext e : (C.movingAut j.val).rangeRestrict g =
          (C.movingAut j.val).rangeRestrict t)⟩
    · intro g a ha
      rw [← Option.some.inj ha]
      exact z.intact_word j.val h g

abbrev smallToken := (z.reader j).token

theorem smallToken_roster :
    (C.activeRepresentatives j.val).filterMap (z.smallToken j) = (z.smallGroup j).roster :=
  (z.reader j).roster

theorem smallToken_read (g : SlotOrbit.Fix z.split.moving j) :
    z.smallToken j (z.upAt j g) = some ((z.smallGroup j).read g) :=
  (z.reader j).read g

theorem smallToken_one : z.smallToken j 1 = some 1 :=
  (z.smallToken_read j 1).trans (congrArg some (map_one _))

theorem smallToken_mul {g h : C.slotFix j.val} {a b : (z.smallGroup j).L}
    (hg : z.smallToken j g = some a) (hh : z.smallToken j h = some b) :
    z.smallToken j (g * h) = some (a * b) :=
  (z.reader j).mul hg hh

end AtomRow
end GI.Vector.Affine.Frame.Chief

end
