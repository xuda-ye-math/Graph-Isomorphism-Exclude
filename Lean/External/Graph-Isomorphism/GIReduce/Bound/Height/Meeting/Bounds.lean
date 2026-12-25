module

public import GIReduce.Bound.Height.Meeting.Embed

@[expose] public section

/-!
# Local costs against the original ambient row actions

The abstract row quotient has the same size as the concrete image
on the letters of that row. The common group first restricts this
image and then quotients it. Neither operation raises its mass or
its cardinality.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented

open GI.Height

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

theorem cut_kernel (i : Fin k) : (x.P.cut i).ker = x.P.original.null i := by
  ext g
  constructor
  · intro h
    have he := Equiv.Perm.ext_iff.mp (MonoidHom.mem_ker.mp h)
    exact ⟨g.property,fun y hy => (x.P.fixed_iff _ _).mpr
      ((x.P.cut_inside i g hy).symm.trans (he y))⟩
  intro h
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro y
  by_cases hy : x.P.owner y = i
  · exact (x.P.cut_inside i g hy).trans ((x.P.fixed_iff _ _).mp (h.2 y hy))
  exact x.P.cut_outside i g hy

def concrete (i : Fin k) : x.Source i ≃* x.Local i := by
  let N : Subgroup x.P.top.ker := x.P.original.null i
  have : N.Normal := x.P.original.null_normal i
  have he : N = (x.P.cut i).ker := (x.cut_kernel i).symm
  change (x.P.top.ker ⧸ N) ≃* _
  exact (QuotientGroup.quotientMulEquivOfEq he).trans
    (QuotientGroup.quotientKerEquivRange (x.P.cut i))

namespace Common

variable [Finite Q] {x} (C : x.Common) (T : C.presented.Cuts)

theorem card [Finite G] (i : Fin k) : Nat.card (T.Child i) ≤ Nat.card (x.Local i) :=
  (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (T.removed i))).trans
    ((C.row_order i).trans (Nat.card_congr (x.concrete i).toEquiv).le)

theorem cost [Finite G] (i : Fin k) : mass (T.Child i) ≤ mass (x.Local i) :=
  (Nat.le_add_left _ _).trans ((mass.quotient (T.removed i)).ge.trans
    ((C.row_mass i).trans (mass.congr (x.concrete i)).le))

variable [Finite G] [DecidableEq Q] (A B : GeneratorCoset C.group)

theorem total :
    (T.frame A B).taskMass ≤ ∑ i, mass (x.Local i) :=
  (T.frame_mass A B).trans (Finset.sum_le_sum fun i _ => C.cost T i)

theorem order {M : ℕ} (h : ∀ i, Nat.clog 2 (Nat.card (x.Local i)) ≤ M) :
    (T.frame A B).maxLog ≤ M :=
  T.frame_order A B (fun i => (Nat.clog_mono_right _ (C.card T i)).trans (h i))

omit [Finite G] in
theorem top : (T.frame A B).topLog ≤ Nat.clog 2 (Nat.card Q) :=
  (T.frame_top A B).le.trans (Nat.clog_mono_right _ C.top_order)

end Common

end GI.Faithful.Linked.Presented
