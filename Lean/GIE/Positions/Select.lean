module

public import GIE.Positions.Direction
public import GIE.Positions.Plain

@[expose] public section

/-! # A single matrix on every active factor, in the recorded order -/

noncomputable section
namespace GIE.Positions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical
variable (x : Root)
open scoped Root

open GI.LogSquared.Alphabet
abbrev named (i : x.Index) := x.chief.activeRows.get i

def pick (i : x.Index) : End x.scalar (x.chief.movingSpace (named x i)) :=
  if h : x.isAlternating i then Choice.matrix (x.alt i h) else 1

theorem prescribe {I J : Type} (e : I ≃ J) (V : J → Type) (F : ∀ i, V (e i)) :
    ∃ f : ∀ j, V j, ∀ i, f (e i) = F i := by
  have h (j : J) : ∃ v : V j, ∀ i, ∀ p : e i = j, p ▸ F i = v := by
    obtain ⟨i,rfl⟩ := e.surjective j
    refine ⟨F i,fun k hk => ?_⟩
    obtain rfl := e.injective hk
    rfl
  choose f hf using h
  exact ⟨f,fun i => (hf (e i) i rfl).symm⟩

def active (a : x.chief.activeSlots) : End x.scalar (x.chief.movingSpace a) :=
  (prescribe x.chief.activeRank.symm (fun a => End x.scalar (x.chief.movingSpace a))
    (pick x)).choose a

theorem ordered (i : x.Index) : active x (named x i) = pick x i :=
  (prescribe x.chief.activeRank.symm (fun a => End x.scalar (x.chief.movingSpace a))
    (pick x)).choose_spec i

theorem by_name (a : x.chief.activeSlots) : ∃ i, named x i = a :=
  x.chief.activeRank.symm.surjective a

theorem active_ne (a : x.chief.activeSlots) : active x a ≠ 0 := by
  obtain ⟨i,rfl⟩ := by_name x a
  rw [ordered,pick]
  split
  · exact Choice.nonzero _
  · have := GI.LogSquared.Coordinates.Native.SlotFrame.positive x.chief (named x i)
    exact one_ne_zero

def linePrice (r : ℕ) (a : x.chief.activeSlots) :=
  (x.width a)^(32*r+1) * (degree x a)^(9*r*Elements.cost)

theorem local_group (main : GI.CFSG) (a : x.chief.activeSlots) {r : ℕ}
    (hd : x.d ≤ 2^r) (hr : degree x a ≤ 2^r) :
    ∃ H : Subgroup (x.chief.slotFix a), H.index ≤ linePrice x r a ∧
      ∀ g ∈ H, ∃ c : x.scalarˣ, ∀ v, active x a ((x.chief.fixedAction a).act g v) =
        (c : x.scalar) • active x a v := by
  obtain ⟨i,rfl⟩ := by_name x a
  rw [ordered,pick]
  have ht := two x (named x i)
  have hw := (x.verified (named x i)).positive
  split
  · rename_i h
    let u := x.alt i h
    exact ⟨Choice.subgroup u,(Choice.cost u hd).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < degree x (named x i)))),
      Choice.proportional u⟩
  · rename_i h
    exact ⟨(x.chief.movingAut (named x i)).ker,(plain x main i h hr).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < x.width (named x i)))),
      fun g hg => x.chief.fixedKernel (named x i) g (MonoidHom.mem_ker.mp hg)⟩

end GIE.Positions
