module

public import GIReduce.Algebra.Finite.Transport.Cut

@[expose] public section

/-!
# Descending a spanning family through a cut

The family need not be independent. As long as the current dimension
exceeds its width, take the first nonzero member. The quotient inherits
the images of the same rows and any subgroup still preserves them.
The lower subspace is already small enough for an ordinary recursive call.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame

open Module

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] {N : Frame p P} {k : ℕ}

structure Family (N : Frame p P) (k : ℕ) where
  size : ℕ
  block : Fin size → List N.V
  spans : (⨆ i, rowSpan (ZMod p) (block i)) = ⊤
  stable : ∀ i, N.action.Stable (rowSpan (ZMod p) (block i))
  width : ∀ i, finrank (ZMod p) (rowSpan (ZMod p) (block i)) ≤ k

namespace Family

variable (B : N.Family k)

def restrict (s : List N.G) : (N.restrict s).Family k where
  size := B.size
  block := B.block
  spans := B.spans
  stable i g := B.stable i g.val
  width := B.width

def upper (C : N.Cut) : C.upper.Family k where
  size := B.size
  block i := (B.block i).map C.U.mkQ
  spans := by
    change (⨆ i, rowSpan (ZMod p) ((B.block i).map C.U.mkQ)) = ⊤
    simp only [Coordinates.rowSpan_image,← Submodule.map_iSup]
    rw [B.spans,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr C.U.mkQ_surjective
  stable i g := by
    let T := (N.action.quotient C.U C.stable).act g
    change (rowSpan (ZMod p) ((B.block i).map C.U.mkQ)).map T =
      rowSpan (ZMod p) ((B.block i).map C.U.mkQ)
    have he : T.comp C.U.mkQ = C.U.mkQ.comp (N.action.act g) := rfl
    rw [Coordinates.rowSpan_image,← Submodule.map_comp,he,Submodule.map_comp]
    exact congrArg (Submodule.map C.U.mkQ) (B.stable i g)
  width i := by
    change finrank (ZMod p) (rowSpan (ZMod p) ((B.block i).map C.U.mkQ)) ≤ k
    rw [Coordinates.rowSpan_image]
    exact (Submodule.finrank_map_le _ _).trans (B.width i)

def active (i : Fin B.size) : Bool :=
  decide (0 < (echelon (B.block i) N.coords.tests).length)

theorem active_iff (i : Fin B.size) :
    B.active i = true ↔ rowSpan (ZMod p) (B.block i) ≠ ⊥ := by
  rw [active,decide_eq_true_eq,N.coords.echelon_dimension,finrank_pos_iff,
    Submodule.nontrivial_iff_ne_bot]

theorem active_some (h : k < N.dimension) :
    ((List.finRange B.size).find? B.active).isSome := by
  apply Option.isSome_iff_ne_none.mpr
  intro hn
  have he : (⊤ : Submodule (ZMod p) N.V) = ⊥ := by
    rw [← B.spans]
    apply bot_unique
    apply iSup_le
    intro i
    exact (of_not_not fun hne =>
      List.find?_eq_none.mp hn i (List.mem_finRange i) ((B.active_iff i).mpr hne)).le
  have := N.dimension_pos_iff.mp (Nat.zero_lt_of_lt h)
  exact top_ne_bot he

def first (h : k < N.dimension) : Fin B.size :=
  ((List.finRange B.size).find? B.active).get (B.active_some h)

theorem first_active (h : k < N.dimension) : B.active (B.first h) = true :=
  List.find?_some (Option.some_get (B.active_some h)).symm

def cut (h : k < N.dimension) : N.Cut where
  rows := B.block (B.first h)
  stable := B.stable _
  nonzero := (B.active_iff _).mp (B.first_active h)
  proper := by
    intro he
    have hd := B.width (B.first h)
    rw [he,finrank_top,← N.dimension_eq] at hd
    exact h.not_ge hd

theorem cut_small (h : k < N.dimension) : (B.cut h).lower.dimension ≤ k := by
  rw [dimension_eq]
  exact B.width _

end Family

end GI.FiniteAlgebra.Dispatch.Frame
