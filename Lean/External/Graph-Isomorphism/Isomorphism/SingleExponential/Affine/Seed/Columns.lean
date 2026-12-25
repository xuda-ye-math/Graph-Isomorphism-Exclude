module

public import Isomorphism.SingleExponential.Affine.Seed.Basis
public import Isomorphism.SingleExponential.Affine.Scalar

@[expose] public section

/-!
# Acting on the homogeneous basis

Column zero is the local translation. Every subsequent column
comes from a quotient linear map applied to an echelon pivot.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic
open Module ActionProgram

section

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {x : Job M} (w : x.Seed)

abbrev unitColumn (s : Fin (rank w + 1)) := augmented (basis w) s
abbrev movedColumn (g : Loop w) (s : Fin (rank w + 1)) :=
  (w.columns (Origin w)).act g (unitColumn w s)

theorem movedColumn_zero (g : Loop w) :
    movedColumn w g 0 = (project w (x.f g.val),1) := by
  rw [movedColumn,unitColumn,augmented_zero]
  change (((w.system.localLinear _).act g 0 + (1 : ZMod p) • w.system.localOffset _ g),1) = _
  rw [map_zero,one_smul,zero_add]
  rfl

theorem movedColumn_succ (g : Loop w) (s : Fin (rank w)) :
    movedColumn w g s.succ = (((w.system.localLinear (Origin w)).act g (basis w s)),0) := by
  rw [movedColumn,unitColumn,augmented_succ]
  change (((w.system.localLinear _).act g (basis w s) +
    (0 : ZMod p) • w.system.localOffset _ g),0) = _
  rw [zero_smul,add_zero]

end

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x)
    (g : ∀ a, Loop (w a)) (hg : Scan.Table Γ (fun a => u a (g a).val))

include h hx hg

theorem firstColumn :
    Word Γ (fun a => Elimination.row (probes (w a)) (movedColumn (w a) (g a) 0)) := by
  let v := fun a => (x a).f (g a).val
  have hv := (hx.evaluate (fun a => (h.view a).some.faithful) (fun a => (g a).val) hg).2
  apply (h.column hx (fun a => project (w a) (v a)) (fun _ => 1)
    (h.projectOne hx v hv) (Coeff.one hx.prime)).congr
  intro a
  rw [movedColumn_zero]

theorem laterColumn (s : ∀ a, Fin (rank (w a))) (hs : Num Γ (fun a => (s a).val)) :
    Word Γ (fun a => Elimination.row (probes (w a)) (movedColumn (w a) (g a) (s a).succ)) := by
  let c := fun a => localChart (w a)
  let T := fun a => ((w a).system.localLinear (Origin (w a))).act (g a)
  let z := fun a => basis (w a) (s a)
  have hn := chartWidth hx w
  have hz : Word Γ (fun a => Elimination.row (c a).tests (z a)) := by
    apply (Elimination.row_at hn (h.pivots hx) (i := s) hs).congr
    intro a
    simp only [c,z,basis,Basis.coe_mk]
  have hv := Operators.eval c (fun a => (c a).tests) T z hx.prime hn hn
    (h.chartGens hx) (h.chartImages hx g hg) hz
  apply (h.column hx (fun a => T a (z a)) (fun _ => 0) hv (Coeff.zero _ _)).congr
  intro a
  rw [movedColumn_succ]

theorem moveColumn (s : ∀ a, Fin (rank (w a) + 1)) (hs : Num Γ (fun a => (s a).val)) :
    Word Γ (fun a => Elimination.row (probes (w a)) (movedColumn (w a) (g a) (s a))) := by
  let P := fun a => (s a).val = 0
  apply cases_word (P := P) (bit_isZero hs)
  · apply ((h.firstColumn hx g hg).reindex (@Subtype.val α P)).congr
    intro i
    rw [show s i.val = 0 from Fin.ext i.property]
    rfl
  let e := @Subtype.val α (fun i => ¬P i)
  let t := fun i : {i // ¬P i} =>
    (⟨(s (e i)).val - 1,by have := (s (e i)).isLt; have : (s (e i)).val ≠ 0 := i.property; omega⟩ : Fin (rank (w (e i))))
  have ht : Num (Γ.reindex e) (fun i => (t i).val) := (hs.reindex e).sub (Num.const _ 1)
  apply ((h.reindex e).laterColumn (hx.reindex e) (fun i => g (e i)) (hg.reindex e) t ht).congr
  intro i
  have he : (t i).succ = s (e i) := by
    apply Fin.ext
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr i.property)
  rw [he]

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
