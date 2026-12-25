module

public import GIE.Structure.Boundary
public import GIE.Packing.Integrity
public import GIE.Closure.Graphs

@[expose] public section

/-! # Minimum singleton closures inside a connected remainder -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

/- We use the sufficient coherence criterion of Neuen, arXiv:2011.14730v3,
Remark 4.13. The closure itself is computed on the ambient palette. Only
the active remainder is used for paths or for minimizing its size. -/

def fixed (C : Cut n) (t : ℕ) (c : Palette n) (x : Fin n) :=
  univ.filter fun y => C.rest y ∧ reach C t c x y

structure Setup (n : ℕ) where
  C : Cut n
  c : Palette n
  t : ℕ
  h : ℕ
  hh : 0 < h
  tall : 3*h^3 ≤ t
  eg : ExcludesCliqueSubdivision C.piece.graph h
  conn : Connected C
  coh : Coherent C t c
  anchor : Fin n
  live : C.rest anchor
  least : ∀ y, C.rest y → (fixed C t c anchor).card ≤ (fixed C t c y).card
  missing : ¬ good C t c anchor

namespace Setup

variable (P : Setup n)

abbrev G := P.C.piece.graph
abbrev diag (x : Fin n) := dial P.c x
abbrev part := fixed P.C P.t P.c

theorem ht : 0 < P.t := lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.pow_pos P.hh)) P.tall

theorem ht' : P.h ≤ P.t :=
  (Nat.le_self_pow (by decide : 3 ≠ 0) P.h).trans (le_trans (by omega) P.tall)

@[simp] theorem mem : y ∈ P.part x ↔ P.C.rest y ∧ reach P.C P.t P.c x y := by
  simp [part,fixed]

theorem self (a : P.C.rest x) : x ∈ P.part x := P.mem.mpr ⟨a,seed _ rfl⟩

theorem sub (a : y ∈ P.part x) : P.part y ⊆ P.part x := by
  intro z v
  obtain ⟨l,s⟩ := P.mem.mp v
  refine P.mem.mpr ⟨l,?_⟩
  have k : (fun i => i = y) ≤ reach P.C P.t P.c x := by
    rintro _ rfl
    exact (P.mem.mp a).2
  have g := cl_mono (c := group P.C P.c) (L := P.c) k (le_refl P.t) _ s
  unfold reach at g
  rwa [idempotent] at g

theorem common (a : P.diag x = P.diag y) :
    ∃ e : Equiv.Perm (Fin n), ∀ z, P.c x z = P.c y (e z) ∧ P.diag z = P.diag (e z) ∧
      (z ∈ P.part x ↔ e z ∈ P.part y) := by
  obtain ⟨e,k⟩ := P.coh.links a
  refine ⟨e,fun z => ⟨(k z).1,P.coh.start (k z).2,?_⟩⟩
  rw [P.mem,P.mem]
  exact and_congr (P.coh.rest (k z).2) (P.coh.close (k z).1)

theorem equal_size (a : P.diag x = P.diag y) : (P.part x).card = (P.part y).card := by
  obtain ⟨e,k⟩ := P.common a
  exact card_equiv e (fun i => (k i).2.2)

end Setup

end GIE.Seeds
