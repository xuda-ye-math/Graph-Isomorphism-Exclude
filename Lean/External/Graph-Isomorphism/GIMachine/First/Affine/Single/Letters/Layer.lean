module

public import GIMachine.First.Affine.Chart.Points
public import GIReduce.Table.Fixed.Estimates.Radical.Oriented

@[expose] public section

/-!
# The natural and orientation parts of a correcting column

The same representative search acts on both parts. Each orientation
pair is permuted by the sign of the local letter permutation.
-/

noncomputable section

namespace GI.RAM.First.Affine.Single.Letters

open GI.Tables GI.Tables.Fixed GI.Tables.Label GI.Tables.Label.Columns

variable (z : Chart.Job) {a : ℕ} (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
  (hs : ¬ z.Small a) {n : ℕ} (τ : RightAction z.x.P (Fin n))
  (hb : z.B.group ≤ τ.toPerm.ker) (p : Fin n)

def coordinates : GI.ChiefStep.sectionGroup z.B.group z.U.group ≃* (Fin z.w.reps.length → Decode.Alt (z.size aut hs)) :=
  z.w.split.trans (MulEquiv.piCongrRight fun _ => z.natural aut hs)

def factorAction : z.x.P →* MulAut (z.w.Index → Decode.Alt (z.size aut hs)) :=
  Chart.Transport.action z.step.context (coordinates z aut hs)

theorem five : 5 ≤ Nat.card (Fin (z.size aut hs)) := by
  rw [Nat.card_fin]
  exact le_trans (by decide : 5 ≤ 7) (z.enough aut hs)

def natural : Marking z.x.P :=
  letI : IsSimpleGroup (Decode.Alt (z.size aut hs)) :=
    alternatingGroup.isSimpleGroup (five z aut hs)
  letI : Group.IsPerfect (Decode.Alt (z.size aut hs)) := GI.Alternating.perfect (five z aut hs)
  let δ := factorAction z aut hs
  let M := Radical.row (B := z.B) (U := z.U) τ hb p (coordinates z aut hs)
  ⟨_,_,Label.Letters.points (z.enough aut hs) δ,Label.Letters.parents (z.enough aut hs) δ,
    Label.Letters.layer (z.enough aut hs) δ,Marks.marked M⟩

def orientation : Marking z.x.P :=
  letI : IsSimpleGroup (Decode.Alt (z.size aut hs)) :=
    alternatingGroup.isSimpleGroup (five z aut hs)
  letI : Group.IsPerfect (Decode.Alt (z.size aut hs)) := GI.Alternating.perfect (five z aut hs)
  let δ := factorAction z aut hs
  ⟨_,_,Label.Letters.signed (z.enough aut hs) δ,Label.Letters.parents (z.enough aut hs) δ,
    Label.Letters.orientations (z.enough aut hs) δ,Finset.univ⟩

theorem combined :
    (natural z aut hs τ hb p).join (orientation z aut hs) =
      ((z.largeColumn aut hs).correct τ hb p z.hd).toMarking := rfl

theorem active :
    (natural z aut hs τ hb p).active =
      Marks.marked (Radical.row (B := z.B) (U := z.U) τ hb p (coordinates z aut hs)) := rfl

theorem natural_action :
    (natural z aut hs τ hb p).points = (z.largeColumn aut hs).space.action := rfl

theorem signed (i : z.w.Index) (j : Fin 2) (g : z.x.P) :
    (orientation z aut hs).points.act (tag i j) g = tag (z.destination i g)
      (Label.Letters.signCode (Equiv.Perm.sign
        (z.letters aut hs (z.normalizer i g) (z.fixed i g)) * Label.Letters.signCode.symm j)) := by
  have : IsSimpleGroup (Decode.Alt (z.size aut hs)) :=
    alternatingGroup.isSimpleGroup (five z aut hs)
  have : Group.IsPerfect (Decode.Alt (z.size aut hs)) := GI.Alternating.perfect (five z aut hs)
  let v := z.enough aut hs
  let t := Label.Letters.marker v
  have ht := Label.Letters.marker_ne v
  have he := Chart.Transport.target z.w (z.natural aut hs) (coordinates z aut hs)
    (Chart.Transport.split_iso_insert z.w _) t ht i (z.destination i g) g (z.index_eq _)
  have hm := Chart.Transport.transport z.w (z.natural aut hs) (coordinates z aut hs)
    (Chart.Transport.split_iso_insert z.w _) t ht i (z.destination i g) g (z.index_eq _)
  change (Label.Letters.signed v (factorAction z aut hs)).act (tag i j) g = _
  simp only [Label.Letters.signed,column_tag,point_tag,Label.Letters.next,
    Label.Letters.letter,factorAction]
  rw [he,hm]
  rfl

end GI.RAM.First.Affine.Single.Letters
