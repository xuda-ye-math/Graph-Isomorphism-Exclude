module

public import GIE.Packing.Domain

@[expose] public section

/-! # Few fixed neighbors of a connected outside set -/

noncomputable section
namespace GIE.Packing

open Finset GIE.Flow GIE.Closure
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y z u v : V} {t h : ℕ}
variable {A B : Finset V}
variable [DecidableEq V]
namespace Partition
variable (p : Partition G t)

theorem wide (eg : ExcludesCliqueSubdivision G h) (hh : 0 < h) (ht : 3*h^3 ≤ t)
    (b : Fin h ↪ V) (z : Fin h → V)
    (a : ∀ i, p.closed (b i)) (w : ∀ i, p.outside (z i)) (e : ∀ i, G.Adj (b i) (z i))
    (c : ∀ i j, p.joins (z i) (z j)) : False := by
  let D := (univ : Finset (Fin h)).image (fun i => p.cell (z i))
  let l : Fin h := ⟨0,hh⟩
  have mem (i) : p.cell (z i) ∈ D := mem_image_of_mem _ (mem_univ i)
  have s : Rooted G p.colors D (p.cell (z l)) := by
    refine ⟨p.member (w l),⟨_,mem l⟩,?_,?_⟩
    · intro i u
      obtain ⟨j,_,rfl⟩ := mem_image.mp u
      exact p.member (w j)
    · intro A u
      obtain ⟨j,_,rfl⟩ := mem_image.mp u
      exact p.connect (c l j)
  refine forbidden eg (lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.pow_pos hh)) ht) p.network s b
    (fun i r => (p.outer r).2 (a i).2) (fun i => ⟨_,mem i,p.all (w i) (a i) (e i)⟩) ?_
  have q : D.card ≤ h := card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin])
  have m : 3 * D.card - 1 < 3 * h := by omega
  exact (Nat.mul_lt_mul_of_pos_right m (Nat.mul_pos hh hh)).trans_le
    (le_trans (by rw [Nat.mul_assoc 3 h,show h*(h*h) = h^3 by simp [pow_succ, Nat.mul_assoc]]) ht)

theorem boundary (eg : ExcludesCliqueSubdivision G h) (hh : 0 < h) (ht : 3*h^3 ≤ t)
    (U D : V → Prop) (a : ∀ x, D x → p.closed x)
    (w : ∀ x, U x → p.outside x) (e : ∀ x, D x → ∃ y, U y ∧ G.Adj x y)
    (c : ∀ x, U x → ∀ y, U y → p.joins x y) : amount D < h := by
  by_contra! v
  have g : Fintype.card (Fin h) ≤ Fintype.card {x // D x} := by
    rwa [Fintype.card_fin,← Nat.card_eq_fintype_card]
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le g
  choose z hZ m using (fun i => e _ (b i).property)
  exact p.wide eg hh ht (b.trans (Function.Embedding.subtype D)) z
    (fun i => a _ (b i).property) (fun i => w _ (hZ i)) m
    (fun i j => c _ (hZ i) _ (hZ j))

end Partition

end GIE.Packing
