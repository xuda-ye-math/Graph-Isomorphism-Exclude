module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Derived
public import GIMachine.First.Quartic.Terminal.Digits
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Inputs for one solvable subgroup selection

The semantic point list can repeat points. Its order is supplied
in addition to the permutation numbering because strong generation
uses the list itself. The position order is always a bijection.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

open WreathAction

structure Scene where
  S : Type
  [groupS : Group S]
  [finiteS : Finite S]
  [decS : DecidableEq S]
  G : Type
  [groupG : Group G]
  [decG : DecidableEq G]
  X : Type
  [finX : Fintype X]
  [decX : DecidableEq X]
  P : Type
  [finP : Fintype P]
  [decP : DecidableEq P]
  w : S →* Wreath G X
  faithful : Function.Injective w
  d : Tables.Subset.Domain X
  R : Domain w P
  b : ℕ
  v : P ≃ Fin b
  t : ℕ
  local_bound : ∀ x, Nat.card (localMap w x).range ≤ 2^t

namespace Scene

attribute [instance] groupS finiteS decS groupG decG finX decX finP decP

variable (a : Scene)

abbrev m := Fintype.card a.X
abbrev n := a.m + a.b
abbrev u := cover a.d a.R a.v
abbrev fuel := Fintype.card a.P * Fintype.card a.P
abbrev cap := max (2^(97*a.m)) (2^a.t)

theorem size : Fintype.card a.P = a.b :=
  (Fintype.card_congr a.v).trans (Fintype.card_fin _)

theorem injective : Function.Injective a.u := EqualizerRAM.faithful _ _ _

def points := Codec.nat.list.put (a.R.points.map fun y => (a.v y).val)

def marks := Codec.nat.list.put (ranks a.d a.R a.v)

end Scene

variable {α β : Type} {Γ : Formula.Context α} {a : α → Scene}

structure Surface (Γ : Formula.Context α) (a : α → Scene) : Prop where
  count : Num Γ (fun i => (a i).m)
  width : Num Γ (fun i => (a i).b)
  cap : Num Γ (fun i => (a i).cap)
  marks : Word Γ (fun i => (a i).marks)
  points : Word Γ (fun i => (a i).points)

namespace Surface

variable (h : Surface Γ a)
include h

theorem pull {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j z, Δ.val (r j) z = Γ.val j (e z)) : Surface Δ (fun z => a (e z)) :=
  ⟨h.count.pull e r he,h.width.pull e r he,h.cap.pull e r he,
    h.marks.pull e r he,h.points.pull e r he⟩

theorem reindex (e : β → α) : Surface (Γ.reindex e) (fun z => a (e z)) :=
  h.pull e id (fun _ _ => rfl)

theorem degree : Num Γ (fun i => (a i).n) := h.count.add h.width

theorem card : Num Γ (fun i => Fintype.card (a i).P) := h.width.congr (fun _ => (Scene.size _).symm)

theorem fuel : Num Γ (fun i => (a i).fuel) := h.card.mul h.card

end Surface

theorem cap_num {m t : α → ℕ} (hm : Num Γ m) (ht : Num Γ (fun i => 2^t i))
    (hB : ∃ B, Num Γ B ∧ ∀ i, 2^m i ≤ B i) :
    Num Γ (fun i => max (2^(97*m i)) (2^t i)) := by
  obtain ⟨B,hB,hb⟩ := hB
  have hc : Num Γ (fun i => 2^(97*m i)) :=
    (Cap.fixed_power (Terminal.twoPow hm hB hb) 97).congr fun i => by
      rw [← pow_mul,Nat.mul_comm (m i)]
  exact (hc.iteLe ht ht hc).congr (fun _ => (max_def ..).symm)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

