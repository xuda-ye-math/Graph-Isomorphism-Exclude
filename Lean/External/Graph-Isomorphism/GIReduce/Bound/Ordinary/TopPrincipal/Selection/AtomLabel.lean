module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.LocalPerm
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Subfamily

@[expose] public section

/-!
# The formal readings of a coordinate label

At a fixed coordinate only two geometric checks remain. The large-slot
test must be invariant, and an element fixing a slot must preserve its
ordered quadruple. The group for each formal reading is computed from
the full slot stabilizer, even if the coordinate stabilizer is smaller.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Selection

open Equiv GI.Vector.Source.Atoms GI.Vector.Coordinates
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}
    {A : N.Packing K a R} (z : Selection A) (H : Subgroup N.G)

abbrev motion := z.π.comp H.subtype

structure AtomLabel where
  C : z.family.I → Prop
  [dec : DecidablePred C]
  Ω : ∀ i, C i → Type
  [fin : ∀ i hi, Fintype (Ω i hi)]
  [eq : ∀ i hi, DecidableEq (Ω i hi)]
  seven : ∀ i hi, 7 ≤ Nat.card (Ω i hi)
  model : ∀ i hi, z.family.T i ≃* alternatingGroup (Ω i hi)
  B : ∀ i hi, Fin 4 → Finset (Ω i hi)
  stable : ∀ (g : H) i,
    (∃ hi : C (z.motion H g i),
      (adaptive d N.dimension).d + 2 < 2 ^ (letters (B (z.motion H g i) hi)).card) ↔
    (∃ hi : C i, (adaptive d N.dimension).d + 2 < 2 ^ (letters (B i hi)).card)
  preserve : ∀ i (hi : C i) (g : SlotOrbit.Fix (z.motion H) i) j x,
    z.localPerm i (model i hi) (seven i hi) (SlotOrbit.up z.π H i g) x ∈ B i hi j ↔
      x ∈ B i hi j

attribute [instance] AtomLabel.dec AtomLabel.fin AtomLabel.eq

namespace AtomLabel

variable {z H} (D : z.AtomLabel H)

def large (i : z.family.I) :=
  ∃ hi : D.C i, (adaptive d N.dimension).d + 2 < 2 ^ (letters (D.B i hi)).card

instance decLarge : DecidablePred D.large := fun i =>
  if hi : D.C i then
    decidable_of_iff ((adaptive d N.dimension).d + 2 < 2 ^ (letters (D.B i hi)).card)
      ⟨fun h => ⟨hi,h⟩,fun ⟨_,h⟩ => h⟩
  else .isFalse fun ⟨h,_⟩ => hi h

def split : SlotSplit (z.motion H) where
  large := D.large
  stable := D.stable

abbrev Big := D.split.Big
abbrev Small := D.split.Small

theorem compressed (i : D.Big) : D.C i.val := i.property.choose

abbrev lettersAt (i : D.Big) := D.Ω i.val (D.compressed i)
abbrev labels (i : D.Big) := D.B i.val (D.compressed i)
abbrev ambient (i : z.family.I) (hi : D.C i) :=
  (z.localPerm i (D.model i hi) (D.seven i hi)).range

theorem full (i : z.family.I) (hi : D.C i) :
    alternatingGroup (D.Ω i hi) ≤ D.ambient i hi :=
  z.alternating_le_localPerm _ _ _

def stationary (i : z.family.I) (hi : D.C i) :
    SlotOrbit.Fix (z.motion H) i →* stabilizer (D.B i hi) (D.ambient i hi) :=
  ((z.localPerm i (D.model i hi) (D.seven i hi)).comp (SlotOrbit.up z.π H i)).codRestrict _
    fun g => (mem_stabilizer _ _ _).mpr ⟨⟨_,rfl⟩,D.preserve i hi g⟩

def readFixed (i : z.family.I) (hi : D.C i) :
    SlotOrbit.Fix (z.motion H) i →* formal (D.B i hi) (D.ambient i hi) :=
  (toFormal _ _).comp (D.stationary i hi)

abbrev J (i : D.Big) := D.ambient i.val (D.compressed i)

theorem hJ (i : D.Big) : alternatingGroup (D.lettersAt i) ≤ D.J i :=
  D.full _ _

abbrev q (i : D.Big) := D.stationary i.val (D.compressed i)
abbrev f := D.split.f
abbrev u := D.split.p D.labels D.J D.q
abbrev subgroup := branch D.labels D.J D.f D.u

theorem u_apply (i : D.Big) (g : D.f.ker) :
    D.u i g = D.readFixed i.val (D.compressed i) (D.split.atFix i g) := rfl

theorem fixed (g : D.subgroup) (i : D.Big) : z.π g.val.val i.val = i.val :=
  D.split.fixed _ _ _ g i

def factors : D.subgroup →* ∀ i, Product (D.labels i) :=
  D.split.factors D.labels D.J D.q D.hJ

theorem big_iff (i : z.family.I) (hi : D.C i) :
    D.split.large i ↔ (adaptive d N.dimension).d + 2 < 2 ^ (letters (D.B i hi)).card :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨hi,h⟩⟩

theorem large_test (i : D.Big) :
    (adaptive d N.dimension).d + 2 < 2 ^ (letters (D.labels i)).card :=
  (D.big_iff i.val _).mp i.property

theorem small_test (i : D.Small) (hi : D.C i.val) :
    2 ^ (letters (D.B i.val hi)).card ≤ (adaptive d N.dimension).d + 2 :=
  le_of_not_gt fun h => i.property ((D.big_iff i.val hi).mpr h)

def bigSlot : D.Big ↪ z.family.I := ⟨Subtype.val,Subtype.val_injective⟩
def smallSlot : D.Small ↪ z.family.I := ⟨Subtype.val,Subtype.val_injective⟩

theorem count : 2 ^ Fintype.card D.Big ≤ N.dimension ^ 2 := z.count_subfamily D.bigSlot

theorem charges (hs : N.action.Simple) (hn : 0 < N.dimension)
    {h : D.Big → ℕ} (hh : ∀ i, h i ^ 2 ≤ N.action.slotDegree (z.family.U i.val))
    (hb : ∀ i j, 2 ^ (D.labels i j).card ≤ h i ^ 32) :
    D.subgroup.index ≤ N.dimension ^ 838 ∧
    2 ^ Fintype.card (Σ i, RetainedLetters (D.labels i)) ≤ N.dimension ^ 128 :=
  z.compressed D.bigSlot D.labels D.J D.f D.u hs hn hh D.large_test hb

end AtomLabel
end GI.Vector.Affine.Frame.Selection
