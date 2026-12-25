module

public import Isomorphism.SingleExponential.Auxiliary.Rectangle.Actions

@[expose] public section

/-!
# The actual signed motion in rectangular coordinates

Compute the right operator on the right extension. Its image belongs
to the left extension by the ideal property. The inverse left operator
then places it back in the rectangle.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Rectangle
open GI.Position.Batches GI.FiniteAlgebra GI.Faithful Module MulOpposite

open Formula First First.Image GI.RAM.Quartic BasisRAM

open GI.Auxiliary.Projection

namespace Entry

def initial (e : Entry) (x : e.V) : e.U := ⟨x.val,e.fixed.leU x.property⟩

def middle (e : Entry) (hs : Forest.Series e.G) (g : e.G) (x : e.V) : e.L :=
  ⟨(push (e.initial x) ((e.movement hs).a.lift g).matrix).val,by
    rw [(e.movement hs).p_apply]
    exact e.fixed.idealL _ (e.fixed.leL x.property) _⟩

theorem final_eq (e : Entry) (hs : Forest.Series e.G) (g : e.G) (x : e.V) :
    ((e.movement hs).acting g x).val =
      (push (e.middle hs g x) ((e.movement hs).b.lift g).matrix).val :=
  (e.movement hs).active g x (e.middle hs g x) rfl

end Entry

namespace Read

variable {α : Type} {Γ : Formula.Context α} {e : α → Entry}
    (h : Read Γ e)
include h

theorem right_lifts : Word (Γ.bindFin fun i => (e i).listed.length)
    (fun z => vector (rowEndBasis (e z.1).uBasis.2)
      ((e z.1).rightExt.E.lift ((e z.1).listed.get z.2)).val) := by
  let m := fun i => (e i).listed.length
  have x := h.liftFin m
  exact x.insideU.mulRight (fun _ => Subtype.val_injective)
    (fun z => (Rectangle.right (e z.1).fixed ((e z.1).listed.get z.2)).val)
    x.algebra _ (x.p_value Sigma.snd (Num.finIndex Γ m))
    (fun z => Rectangle.right_apply (e z.1).fixed _)

theorem left_lifts : Word (Γ.bindFin fun i => (e i).listed.length)
    (fun z => vector (rowEndBasis (e z.1).lBasis.2)
      ((e z.1).leftExt.E.lift ((e z.1).listed.get z.2)).val) := by
  let m := fun i => (e i).listed.length
  have x := h.liftFin m
  exact x.insideL.mulLeft (fun _ => Subtype.val_injective)
    (fun z => (Rectangle.left (e z.1).fixed ((e z.1).listed.get z.2)).val)
    x.algebra _ (x.r_inverse Sigma.snd (Num.finIndex Γ m))
    (fun z => Rectangle.left_apply (e z.1).fixed _)

variable (hd : Num Γ (fun i => (e i).degree)) (hs : ∀ i, Forest.Series (e i).G)
    (g : ∀ i, (e i).G) (hg : Scan.Table Γ (fun i => (e i).u (g i)))

include hd hg

theorem motion (x : ∀ i, (e i).V)
    (hx : Word Γ (fun i => vector (e i).vBasis.2 (x i))) :
    Word Γ (fun i => vector (e i).vBasis.2 (((e i).movement (hs i)).acting (g i) (x i))) := by
  let a := fun i => (e i).initial (x i)
  let b := fun i => (e i).middle (hs i) (g i) (x i)
  have ha := h.insideU.back (fun _ => Subtype.val_injective) a (h.inside.apply x hx)
  have hu := h.rightScreen.applySigned hs hd (fun i => (e i).u) (fun i => (e i).faithful)
    (fun i => (e i).listed) (fun i => (e i).listed_top) h.labels h.right_lifts g hg a ha
  have hb := h.insideL.back (fun _ => Subtype.val_injective) b (h.insideU.apply _ hu)
  have hl := h.leftScreen.applySigned hs hd (fun i => (e i).u) (fun i => (e i).faithful)
    (fun i => (e i).listed) (fun i => (e i).listed_top) h.labels h.left_lifts g hg b hb
  apply h.inside.back (fun _ => Subtype.val_injective)
  exact (h.insideL.apply _ hl).congr fun i => congrArg (e i).vector
    ((e i).final_eq (hs i) (g i) (x i)).symm

theorem motion_table :
    Word Γ (fun i => operation (e i).vBasis.2 (((e i).movement (hs i)).acting (g i))) := by
  let n := fun i => (e i).vBasis.1
  have y := h.liftFin n
  exact h.inside.source.collect _ _ (y.motion (hd.liftFin n) (fun z => hs z.1)
    (fun z => g z.1) (hg.liftFin n) (fun z => (e z.1).vBasis.2 z.2)
    (y.inside.source.entry Sigma.snd (Num.finIndex Γ n)))

end Read

end GI.RAM.Auxiliary.SingleExponential.Components
