module

public import GIReduce.Auxiliary.SingleExponential.SmallTable.Intersection
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Compute
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Executing the faithful equality traversal

Both anchors are tested on inverse images in the given numbering.
The final projection keeps the original representative and the exact
sublist selected by the membership test.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Tables
open GI.Tables.SingleExponential

namespace Equality

open GI.Position GI.Position.Batches GI.RAM.QuarticProjection
open GI.RAM.ShortRead First.Quartic.Inflation.Affine.Mixed

section

variable {d s : ℕ} {G : Type} [Group G] (R : Numbered d s G)

def model : Listed.Model where
  S := G
  H := Unit
  Y := Fin s × Unit
  source := inferInstance
  base := inferInstance
  eqS := R.injective.decidableEq
  eqY := inferInstance
  finite := inferInstance
  q := s
  n := s
  w := Letters.slots R
  u := R.action
  inj := R.injective
  R := Letters.anchors R

theorem run_eq (p : Coupling.Pair G) :
    let _ := R.injective.decidableEq
    Equalizer.run (Letters.anchors R) (Positions.numbers s) p =
      (model R).run (Equalizer.input p) := by
  let _ := R.injective.decidableEq
  dsimp only
  rw [Equalizer.run,Fintype.card_fin]
  rfl

end

variable {α : Type} {Γ : Formula.Context α} {G : α → Type} {d s : α → ℕ}
    [∀ i, Group (G i)] (R : ∀ i, Numbered (d i) (s i) (G i))
    (hs : Num Γ s) (hb : Num Γ (fun i => 2 ^ s i))

include hs hb

theorem visible : Listed.Visible Γ (fun i => model (R i)) := by
  have hy : Num Γ (fun i => Fintype.card (Fin (s i) × Unit)) :=
    hs.congr fun i => by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one]
  refine ⟨hs,hs,hy,⟨_,hb,fun _ => le_rfl⟩,?_,?_⟩
  · intro _ _ _ _ _ h
    exact h
  intro β Δ e inc i hi γ Θ f u hu g h hg hh
  let j : Inclusion Δ Θ f := ⟨u,hu⟩
  have hn := (hs.weaken inc).weaken j
  have ht := hi.weaken j
  apply (First.Quartic.LabelScheme.bit_eq_num
    ((hg.inv hn).apply (j := fun z => i (f z)) ht)
    ((hh.inv hn).apply (j := fun z => i (f z)) ht)).congr
  intro z
  apply congrArg bit
  exact propext (Fin.val_inj.trans (Letters.compare (R (e (f z))) (i (f z)) (g z) (h z)).symm)

theorem meet_word (a b : ∀ i, GeneratorCoset (G i))
    (hl : Word Γ (fun i => Pullback.coset (R i).action (a i)))
    (hr : Word Γ (fun i => Pullback.coset (R i).action (b i))) :
    Word Γ (fun i => Pullback.reply (R i).action (Letters.meet (R i) (a i) (b i))) := by
  let _ : ∀ i, DecidableEq (G i) := fun i => (R i).injective.decidableEq
  let p : ∀ i, Coupling.Pair (G i) := fun i => ⟨a i,b i⟩
  let u := fun i => (R i).action
  let M := fun i => model (R i)
  let A := fun i => Letters.anchors (R i)
  let z := fun i => (Equalizer.run (A i) (Positions.numbers (s i)) (p i)).answer
  have ht := Listed.compute_word M (fun i => Equalizer.input (p i))
    (visible R hs hb) (EqualizerRAM.product u p hl hr hs)
  have hz : Word Γ (fun i => Pullback.reply (Wreath.square (u i)) (z i)) := by
    apply ht.congr
    intro i
    dsimp only [z,A]
    rw [run_eq]
    rfl
  exact Cyclic.project u (fun i => (R i).injective)
    (fun i => Sift.fastMember (A i).action (A i).points)
    (fun i => Sift.fastMember_correct _ (A i).injective _ (A i).complete) z hs hz

end Equality

end GI.RAM.Auxiliary.SingleExponential.SmallTable
