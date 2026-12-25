module

public import GIE.Groups.Cross

@[expose] public section

/-! # Search the same threshold for two independently ordered graphs -/

noncomputable section
namespace GIE.Groups

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Pieces GIE.Cores GIE.Closure Equiv GIE.Trees GIE.Arrays GIE.Machine

variable {n b t : ℕ}
open GIE.Search GI.Recovery

structure Input where
  r : ℕ
  s : ℕ
  G : Search.Graph r
  H : Search.Graph s
  x : Rows r
  y : Rows s
  first : Presents x G
  second : Presents y H

namespace Input

variable (a : Input)

def word := encodePair a.x a.y
def order := max a.r a.s
def works (b : ℕ) := Works a.G b ∧ Works a.H b

theorem top (h : a.order ≤ degree b) : a.works b :=
  ⟨Ink.pass (large _ _ ((le_max_left ..).trans h)),
    Ink.pass (large _ _ ((le_max_right ..).trans h))⟩

theorem found : ∃ i : Fin (a.order+1), a.works (i.val+2) :=
  ⟨⟨a.order,Nat.lt_succ_self _⟩,a.top ((Nat.le_add_right _ _).trans (fits _))⟩

def packet : Packet where
  r := a.r
  s := a.s
  G := a.G
  H := a.H
  plan := ⟨(Machine.first a.found).val+2,degree ((Machine.first a.found).val+2),0,
    threshold (Nat.le_add_left ..),fits _⟩
  left := (first_hit a.found).1
  right := (first_hit a.found).2

theorem lo : 2 ≤ a.packet.b := Nat.le_add_left ..

theorem least (e : 2 ≤ b) (h : a.works b) : a.packet.b ≤ b := by
  let j := Machine.first a.found
  change j.val+2 ≤ b
  by_contra! r
  let i : Fin (a.order+1) := ⟨b-2,by omega⟩
  apply first_miss a.found i (show i.val < j.val from by unfold i; simp; omega)
  rwa [show i.val+2 = b from Nat.sub_add_cancel e]

theorem linear : degree a.packet.b ≤ 32*(a.order+1) := by
  have w := a.lo
  by_cases e : a.packet.b = 2
  · rw [e]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos a.order)
  have z : degree (a.packet.b-1) < a.order := by
    by_contra! h
    have := a.least (b := a.packet.b-1) (by omega) (a.top h)
    omega
  calc
    _ ≤ degree (2*(a.packet.b-1)) := Nat.pow_le_pow_left (by omega) _
    _ = 32 * degree (a.packet.b-1) := Threshold.double_fifth _
    _ ≤ _ := Threshold.next_small _ a.order z

def promise (h : ℕ) := ExcludesCliqueSubdivision a.G h ∧ ExcludesCliqueSubdivision a.H h

theorem width {h : ℕ} (e : a.promise h) (r : 2 ≤ b)
    (f : BoundaryBound h b (degree b)) (g : SeedClass h (degree b)) : a.packet.b ≤ b :=
  a.least r ⟨Ink.pass (structural f g e.1),Ink.pass (structural f g e.2)⟩

theorem valid : GIE.FullCorrect a.G a.H a.packet.output := a.packet.correct

end Input

end GIE.Groups
