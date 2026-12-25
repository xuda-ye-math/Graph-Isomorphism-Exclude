module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Pencils

@[expose] public section

/-!
# Computing and displaying a relaxed demand

The first leaf's radical test chooses the branch. Both branches preserve
the labels and witnesses. The visible kernels and test spaces suffice to
use the relaxed leaves in the level scan and to form the later requests.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.Derived
open GI.Position.Batches Module Formula First First.Image GI.Faithful
open GI.RAM.Quartic GI.FiniteAlgebra First.Quartic.Inflation BasisRAM Ideals Aggregate

namespace Arrows

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {C : α → Type} [∀ i, Ring (C i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (C i)}

theorem subbasisBranch (s : Shown Γ b) (P : α → Prop) (hp : Num Γ (fun i => bit (P i)))
    (V : ∀ i, Submodule (ZMod (p i)) (C i))
    (yes : Subbasis (Γ.reindex (@Subtype.val α P)) (fun i => b i.val) (fun i => V i.val))
    (no : Subbasis (Γ.reindex (@Subtype.val α fun i => ¬P i)) (fun i => b i.val) (fun i => V i.val)) :
    Subbasis Γ b V :=
  reduced s V (fun i => Common.rows (b i) (V i)) (fun i => Common.rows_span (b i) (V i))
    (cases_word hp (CommonRAM.rows yes) (CommonRAM.rows no))

end Arrows

namespace Listed

open GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)} {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
    (h : Listed Γ q d A)
    (lin : ∀ i, (A i).Linear) (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
include h

theorem relaxTag : Num Γ (fun i => Arrows.tag ((q i).relax d (A i) (lin i))) := by
  apply (firstJacobsonBot h).congr
  intro i
  by_cases h0 : Ring.jacobson ((A i).rules.K (A i).first) = ⊥
  · rw [bit_true h0, Comparison.relax_pencil _ _ _ _ h0]
    rfl
  · rw [bit_false h0, Comparison.relax_radical _ _ _ _ h0]
    rfl

include hb

theorem relaxRows (z : ∀ i, (A i).Index) (hz : Num Γ (fun i => (z i).val)) :
    Subbasis Γ (fun i => ((q i).localBasis d ((A i).c (z i))).2)
      (fun i => Arrows.tests ((q i).relax d (A i) (lin i)) (z i)) ∧
    Subbasis Γ (fun i => ((q i).localBasis d ((A i).c (z i))).2)
      (fun i => (((q i).relax d (A i) (lin i)).K (z i)).toSubmodule) := by
  let P := fun i => Ring.jacobson ((A i).rules.K (A i).first) = ⊥
  let v := fun i => (q i).relax d (A i) (lin i)
  let b := fun i => ((q i).localBasis d ((A i).c (z i))).2
  let T := fun i => Arrows.tests (v i) (z i)
  let K := fun i => ((v i).K (z i)).toSubmodule
  have a := (h.known.toView.localCorner d (fun i => (A i).c (z i)) (h.atRow z hz).center).algebra
  have yes : Subbasis (Γ.reindex (@Subtype.val α P)) (fun i => b i.val) (fun i => T i.val) ∧
      Subbasis (Γ.reindex (@Subtype.val α P)) (fun i => b i.val) (fun i => K i.val) := by
    let e := @Subtype.val α P
    have t := (h.reindex e).pencils (fun i => lin i.val) (fun i => i.property)
      (hb.reindex e) (fun i => z i.val) (hz.reindex e)
    have m := Arrows.centralizer (a.reindex e) t
    have hT : (fun i : Subtype P => T i.val) =
        fun i : Subtype P => ((q i.val).pencils d (A i.val) (lin i.val) i.property).T (z i.val) := by
      funext i
      unfold T v
      rw [Comparison.relax_pencil _ _ _ _ i.property]
      rfl
    have hK : (fun i : Subtype P => K i.val) =
        fun i : Subtype P => (((q i.val).pencils d (A i.val) (lin i.val) i.property).centralizer
          (z i.val)).toSubmodule := by
      funext i
      unfold K v
      rw [Comparison.relax_pencil _ _ _ _ i.property]
      rfl
    rw [hT, hK]
    exact ⟨t, m⟩
  let N := fun i => ¬P i
  have no : Subbasis (Γ.reindex (@Subtype.val α N)) (fun i => b i.val) (fun i => T i.val) ∧
      Subbasis (Γ.reindex (@Subtype.val α N)) (fun i => b i.val) (fun i => K i.val) := by
    let e := @Subtype.val α N
    have t := ((h.reindex e).atRow (fun i => z i.val) (hz.reindex e)).kernel
    have m := radicalAlgebraSubbasis (a.reindex e) t
    have hT : (fun i : Subtype N => T i.val) =
        fun i : Subtype N => ((A i.val).rules.K (z i.val)).toSubmodule := by
      funext i
      unfold T v
      rw [Comparison.relax_radical _ _ _ _ i.property]
      rfl
    have hK : (fun i : Subtype N => K i.val) =
        fun i : Subtype N => (GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.radicalAlgebra
          ((A i.val).rules.K (z i.val))).toSubmodule := by
      funext i
      unfold K v
      rw [Comparison.relax_radical _ _ _ _ i.property]
      rfl
    rw [hT, hK]
    exact ⟨t, m⟩
  have s : Shown Γ b := ⟨a.prime, a.size⟩
  have p := firstJacobsonBot h
  exact ⟨Arrows.subbasisBranch s P p T yes.1 no.1, Arrows.subbasisBranch s P p K yes.2 no.2⟩

theorem relax : Arrows.Visible Γ q d A (fun i => (q i).relax d (A i) (lin i)) where
  source := h
  listed := {
    known := h.known
    action := h.action
    leaf := by
      intro β Δ e inc z hz
      have l := h.leaf inc z hz
      exact ⟨l.center, ((h.weaken inc).relaxRows (fun i => lin (e i)) (hb.weaken inc) z hz).2,
        l.transfer⟩
    label := h.label }
  branch := h.relaxTag lin
  read {_ _ e} inc z hz :=
    ((h.weaken inc).relaxRows (fun i => lin (e i)) (hb.weaken inc) z hz).1

end Listed

end GI.RAM.Auxiliary.SingleExponential.Components
