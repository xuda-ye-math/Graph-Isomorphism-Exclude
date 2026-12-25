module

public import GIMachine.Quartic.Solvable.Selection.ChiefMove
public import GIMachine.Quartic.Solvable.Selection.Center

@[expose] public section

/-!
# The center decision in a derived layer

If the center already lies in the scalar subgroup, the semantic
constructor carries the index bound for the chief-section search.
Otherwise the exact center generators form both lists of the restart.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

open GI.FiniteAlgebra.Solvable Subgroup
open scoped IsMulCommutative

section

variable (B : Frame) (X : B.N.Stage) (hn : 0 < B.N.dimension)
    (d : List B.N.G) (hc : listGroup d ≤ X.C)
    (hd : ⁅listGroup d,listGroup d⁆ ≤ X.A)

include hc in
theorem centralizes : X.A ≤ B.N.central (listGroup d) :=
  X.layer.le.trans (commuteWith_flip hc)

def centerOf (hc : listGroup d ≤ X.C) :=
  let _ := B.N.algebra_commutes X.commutes
  B.N.centerList X.a d hd (centralizes B X d hc)

variable [(listGroup d).Normal] (ha : X.A < listGroup d)

private theorem index_case (hi : X.A.relIndex (listGroup d) ≤ B.N.dimension ^ 2) :
    X.A.relIndex (listGroup d) ≤ B.N.dimension ^ 2 ∧
    move B X (X.onSmallLayer hn d ha hc hi) = chief B X (B.N.chiefRows X.a d) :=
  ⟨hi,small_eq B X hn d ha hc hi⟩

variable [IsDomain (B.N.algebra X.A)]

theorem derived_cases :
    let z := centerOf B X d hd hc
    let w := move B X (X.onDerived hn d ha hc hd)
    (B.N.contains X.a z = true →
      X.A.relIndex (listGroup d) ≤ B.N.dimension ^ 2 ∧ w = chief B X (B.N.chiefRows X.a d)) ∧
    (¬B.N.contains X.a z = true → w = push B z z) := by
  unfold Dispatch.Frame.Stage.onDerived
  dsimp only
  split
  · rename_i ht
    exact ⟨fun _ => index_case B X hn d hc ha _,fun h => (h ht).elim⟩
  · rename_i ht
    exact ⟨fun h => (ht h).elim,fun _ => rfl⟩

end

variable {X : ∀ i, (F i).N.Stage} {d : ∀ i, List (F i).N.G}
    [∀ i, IsDomain ((F i).N.algebra (X i).A)]
    [∀ i, (listGroup (d i)).Normal]

theorem derived_word (ev : Evaluates) (av : Multiplicative.Available)
    (h : Visible Γ F X) (hn : ∀ i, 0 < (F i).N.dimension) (hs : Gens Γ F d)
    (ha : ∀ i, (X i).A < listGroup (d i)) (hc : ∀ i, listGroup (d i) ≤ (X i).C)
    (hd : ∀ i, ⁅listGroup (d i),listGroup (d i)⁆ ≤ (X i).A) :
    Word Γ (fun i => move (F i) (X i)
      ((X i).onDerived (hn i) (d i) (ha i) (hc i) (hd i))) := by
  have : ∀ i, IsMulCommutative ((F i).N.algebra (X i).A) :=
    fun i => (F i).N.algebra_commutes (X i).commutes
  let z := fun i => centerOf (F i) (X i) (d i) (hd i) (hc i)
  have center : Gens Γ F z :=
    centerList (a := fun i => (X i).a) ev av h.data hs hd
      (fun i => centralizes (F i) (X i) (d i) (hc i))
  have cases' := fun i => derived_cases (F i) (X i) (hn i) (d i) (hc i) (hd i) (ha i)
  apply cases_word (h.scalar.contains center h.data.degree)
  · let u := @Subtype.val α (fun i => (F i).N.contains (X i).a (z i) = true)
    apply (small_word_of_layer ev (h.reindex u) (hs.reindex u)
      (fun j => ((cases' j.val).1 j.property).1)).congr
    intro j
    exact ((cases' j.val).1 j.property).2.symm
  · let u := @Subtype.val α (fun i => ¬(F i).N.contains (X i).a (z i) = true)
    apply (push_word (center.reindex u) (center.reindex u)).congr
    intro j
    exact ((cases' j.val).2 j.property).symm

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
