module

public import GIE.Vectors.Iterate
public import GIE.Backend.Space

@[expose] public section

/-! # One coprime program for all dimensions and all group orders -/

noncomputable section
namespace GIE.Vectors.Query

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Labels GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.FiniteAlgebra GI.LogSquared.ModuleTest GIE.Machine

variable {α : Type} {Γ : Context α} {z : α → Query}

open scoped Classical
abbrev SlotsFor := Positions (fun q : Query => q.N.dimension)

variable (main : GI.CFSG) {k l : ℕ} (L : Backend.Leaves l Slots.exponent) (S : Backend.Tables l)

def ith (v : SlotsFor) := v.1.atStep v.2.val
def good (v : SlotsFor) := (ith v).U ≠ ⊥
def slotInput := indexed input (fun q => q.N.dimension)

theorem slot (h : k+8 ≤ l) : Routine k (fun v : SlotsFor => v.1.d) slotInput
    (fun v => Solvable.reply v.1.act (v.1.component main L S v.2)) := by
  refine Routine.branch good ?_ ?_ ?_
  · intro β Δ e w
    obtain ⟨hj,r⟩ := readNat w
    have u := read (z := fun i => (e i).1) r
    exact u.nonempty (fun i => ith (e i)) (u.stage hj)
  · let f := fun v : Subtype good => (ith v.val).request v.property
    refine Routine.pre (((Simple.routine main L S h).pull f).congr ?_) ?_
    · intro v
      change _ = Solvable.reply v.val.1.act ((ith v.val).cell main L S)
      erw [Screen.cell,dite_eq_left v.property]
      rfl
    · intro β Δ e w
      obtain ⟨hj,r⟩ := readNat w
      have u := read (z := fun i => (e i).val.1) r
      exact u.request (fun i => ith (e i).val) (u.stage hj) (fun i => (e i).property)
  · apply Routine.poly
    intro β Δ e w
    have u := read (z := fun i => (e i).val.1) (readNat w).2
    apply ((Word.bit Δ true).append
      (Word.append u.data.perms (Scan.Table.identity u.data.degree))).congr
    intro i
    change _ = Solvable.reply (e i).val.1.act ((ith (e i).val).cell main L S)
    erw [Screen.cell,dite_eq_right (e i).property]
    simp only [Solvable.reply,Option.map_some,GeneratorCoset.project,map_one]
    rfl

theorem routine (h : k+16 ≤ l) :
    Routine k Query.d input (fun q => Solvable.reply q.act (q.solve main L S).answer) :=
  S.simultaneous group (component main L S) (by omega)
    (fun e w => (read (z := e) w).data.dimension)
    (fun e w => (read (z := e) w).present) (slot main L S h)

def fromSpace {p : ℕ} [Fact p.Prime] {G V : Type} [Group G] [DecidableEq G]
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] {v t : ℕ}
    (D : Acting G v t) (hp : p.Coprime (Nat.card G)) (b : Space (ZMod p) V)
    (a : LinearRight (ZMod p) G V) (x y : V) : Query where
  d := t
  p := p
  s := v
  N := D.frame a b.coords
  act := D.embedding
  view := ⟨Equiv.refl _,by simp [Acting.frame], fun g i => by
    change (RightAction.ofPerm D.embedding).toPerm (show G from g) i = D.embedding g i
    erw [RightAction.toPerm_ofPerm]⟩
  degree := D.degree
  small := D.small
  coprime := hp
  source := x
  target := y

def solver : CoprimeSolver :=
  ⟨fun D hp b a x y => (fromSpace D hp b a x y).solve main L S⟩

end GIE.Vectors.Query
