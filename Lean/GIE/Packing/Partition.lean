module

public import GIE.Packing.Clique
public import GIE.Closure.Stable

@[expose] public section

/-! # Restricting an equitable partition to an active part of the graph -/

noncomputable section
namespace GIE.Packing

open Finset GIE.Flow GIE.Closure
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y z u v : V} {t h : ℕ}
variable {A B : Finset V}

theorem number (P : V → Prop) [DecidablePred P] :
    (univ.filter P).card = amount P := by
  rw [amount,Nat.card_eq_fintype_card,Fintype.card_subtype]

structure Partition (G : SimpleGraph V) (t : ℕ) where
  active : V → Prop
  rel : V → V → Prop
  equiv : Equivalence rel
  preserve : ∀ ⦃x y⦄, rel x y → (active x ↔ active y)
  split : ∀ x, amount (rel x) ≤ t → point rel x
  balance : ∀ ⦃x y⦄, active x → rel x y → ∃ f : Equiv.Perm V,
    ∀ z, rel z (f z) ∧ (active z → (G.Adj x z ↔ G.Adj y (f z)))

namespace Partition

variable (p : Partition G t)

def closed (x : V) := p.active x ∧ point p.rel x
def outside (x : V) := p.active x ∧ ¬point p.rel x
def edge (x y : V) := p.outside x ∧ p.outside y ∧ G.Adj x y
abbrev joins := Relation.ReflTransGen p.edge

instance : Std.Symm p.edge := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩

def cell (x : V) := univ.filter (p.rel x)

@[simp] theorem mem : y ∈ p.cell x ↔ p.rel x y := by simp [cell]

theorem self (x : V) : x ∈ p.cell x := p.mem.mpr (p.equiv.refl _)

theorem same (h : p.rel x y) : p.cell x = p.cell y := by
  unfold cell
  rw [block_eq p.equiv h]

omit [Fintype V] in
theorem stays (a : p.outside x) (h : p.rel x y) : p.outside y := by
  refine ⟨(p.preserve h).mp a.1,fun b => a.2 ?_⟩
  exact (b _ (p.equiv.symm h)) ▸ b

theorem large (a : p.outside x) : t < (p.cell x).card := by
  rw [cell,number]
  exact lt_of_not_ge (fun e => a.2 (p.split _ e))

theorem all (a : p.outside y) (b : p.closed x) (e : G.Adj x y) :
    ∀ z ∈ p.cell y, G.Adj x z := by
  intro z hz
  obtain ⟨f,k⟩ := p.balance a.1 (p.mem.mp hz)
  have u := ((k x).2 b.1).mp e.symm
  rw [← b.2 _ (k x).1] at u
  exact u.symm

theorem regular (a : p.outside x) (b : p.outside y) :
    Regular G.Adj (p.cell x) (p.cell y) := by
  intro z hz w hw
  have l := p.equiv.trans (p.equiv.symm (p.mem.mp hz)) (p.mem.mp hw)
  obtain ⟨e,k⟩ := p.balance (p.stays a (p.mem.mp hz)).1 l
  unfold count
  simp only [cell,filter_filter,number]
  apply through e
  intro u
  have s : p.rel y u ↔ p.rel y (e u) :=
    ⟨fun d => p.equiv.trans d (k _).1,fun d => p.equiv.trans d (p.equiv.symm (k _).1)⟩
  exact ⟨fun h => ⟨s.mp h.1,((k _).2 (p.stays b h.1).1).mp h.2⟩,
    fun h => ⟨s.mpr h.1,((k _).2 (p.stays b (s.mpr h.1)).1).mpr h.2⟩⟩

end Partition

end GIE.Packing
