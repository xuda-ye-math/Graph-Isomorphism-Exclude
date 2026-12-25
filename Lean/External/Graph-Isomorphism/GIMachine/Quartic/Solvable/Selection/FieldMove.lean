module

public import GIMachine.Quartic.Solvable.Selection.LayerMove
public import GIMachine.Quartic.Solvable.Selection.Derived

@[expose] public section

/-!
# The centralizer branch over a field

Containment in the scalar group finishes the selection. Failure gives
the precise last derived layer together with the proofs needed for
the center computation. No group-theoretic witness is stored on tape.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

open Subgroup

section

variable (B : Frame) (X : B.N.Stage) (hn : 0 < B.N.dimension)
    [IsDomain (B.N.algebra X.A)]

def Descends (d : List B.N.G) (m : X.Move) : Prop :=
  ∃ (normal : (listGroup d).Normal) (ha : X.A < listGroup d)
    (hc : listGroup d ≤ X.C) (hd : ⁅listGroup d,listGroup d⁆ ≤ X.A),
    let _ := normal
    m = X.onDerived hn d ha hc hd

private theorem descends (d : List B.N.G) [(listGroup d).Normal]
    (ha : X.A < listGroup d) (hc : listGroup d ≤ X.C)
    (hd : ⁅listGroup d,listGroup d⁆ ≤ X.A) :
    Descends B X hn d (X.onDerived hn d ha hc hd) :=
  ⟨inferInstance,ha,hc,hd,rfl⟩

theorem field_cases :
    let c := B.N.centralList X.e
    let m := X.onField hn
    (B.N.contains X.a c = true →
      move B X m = Codec.nat.put 0 ++ (Codec.nat.put 1 ++ B.groupWord X.a)) ∧
    (¬B.N.contains X.a c = true → Descends B X hn (B.N.layerRows X.a c) m) := by
  unfold Dispatch.Frame.Stage.onField
  dsimp only
  split
  · rename_i ht
    exact ⟨fun _ => rfl,fun h => (h ht).elim⟩
  · rename_i ht
    refine ⟨fun h => (ht h).elim,fun _ => ?_⟩
    have hA : (listGroup X.a).Normal := X.normalA
    have hE : X.E.Normal := X.normalE
    let c := B.N.centralList X.e
    have he : listGroup c = X.C := B.N.centralList_eq _ (X.central_bound hn)
    have hN : (listGroup c).Normal := he.symm ▸ B.N.central_normal _
    have hl : X.A < listGroup c := lt_of_le_not_ge (X.layer.central.trans he.ge)
      (fun h => ht ((B.N.contains_iff X.a c).mpr h))
    have hD := B.N.layerRows_spec_of_le X.a c hl X.residual
    have hnorm := hD.1
    exact descends B X hn _ hD.2.1 (hD.2.2.1.trans he.le) hD.2.2.2

end

variable {X : ∀ i, (F i).N.Stage} [∀ i, IsDomain ((F i).N.algebra (X i).A)]

theorem field_word (ev : Evaluates) (av : Multiplicative.Available)
    (h : Visible Γ F X) (hn : ∀ i, 0 < (F i).N.dimension) :
    Word Γ (fun i => move (F i) (X i) ((X i).onField (hn i))) := by
  let c := fun i => (F i).N.centralList (X i).e
  have hc : Gens Γ F c :=
    centralList ev h.data h.layer (fun i => (X i).central_bound (hn i))
  have cases' := fun i => field_cases (F i) (X i) (hn i)
  apply cases_word (h.scalar.contains hc h.data.degree)
  · let u := @Subtype.val α (fun i => (F i).N.contains (X i).a (c i) = true)
    apply (Word.append (Num.const _ 0).put
      (Word.append (Num.const _ 1).put (h.scalar.reindex u))).congr
    intro j
    exact ((cases' j.val).1 j.property).symm
  · let u := @Subtype.val α (fun i => ¬(F i).N.contains (X i).a (c i) = true)
    let d := fun i => (F i).N.layerRows (X i).a (c i)
    have hd : Gens Γ F d := layerRows h.data h.scalar hc
    have down (j : {i // ¬(F i).N.contains (X i).a (c i) = true}) :=
      (cases' j.val).2 j.property
    unfold Descends at down
    choose normal ha le comm he using down
    apply (derived_word ev av (h.reindex u) (fun j => hn j.val) (hd.reindex u) ha le comm).congr
    intro j
    exact congrArg (move (F j.val) (X j.val)) (he j).symm

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
