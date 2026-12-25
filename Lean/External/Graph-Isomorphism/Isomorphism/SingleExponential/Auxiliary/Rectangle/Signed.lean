module

public import Isomorphism.SingleExponential.Auxiliary.Rectangle.Adjust
public import Isomorphism.SingleExponential.Auxiliary.Central.Signed

@[expose] public section

/-!
# Computing a signed operator on one side

The ordered list of supplied lifts is needed only at the generator
labels. All other labels are evaluated by the signed section procedure.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Rectangle
open GI.Position.Batches GI.FiniteAlgebra GI.Faithful Module MulOpposite

open Formula First First.Image GI.RAM.Quartic BasisRAM

open GI.Auxiliary.Projection

namespace Screen

variable {α : Type} {Γ : Formula.Context α} {t : α → Extension} (h : Screen Γ t)
    (hs : ∀ i, Forest.Series (t i).G)
    {d : α → ℕ} (hd : Num Γ d)
    (u : ∀ i, (t i).G →* Perm (d i)) (hu : ∀ i, Function.Injective (u i))
    (s : ∀ i, List (t i).G) (top : ∀ i, listGroup (s i) = ⊤)
    (hl : PermList Γ (fun i => (s i).map (u i)))
    (hw : Word (Γ.bindFin fun i => (s i).length)
      (fun z => vector (rowEndBasis (t z.1).b.2) ((t z.1).E.lift ((s z.1).get z.2)).val))
    (g : ∀ i, (t i).G) (hg : Scan.Table Γ (fun i => u i (g i)))

include h hd hu top hl hw hg

theorem signed :
    Word Γ (fun i => vector (rowEndBasis (t i).b.2)
      (((t i).signed (hs i)).lift (g i)).matrix.val) := by
  let P := fun i => (t i).problem (hs i) (u i) (hu i)
  let raw := fun i => (t i).raw (hs i)
  have hv : Lifts.Visible Γ (fun i => (P i).s) := ⟨h.space.prime,h.space.size⟩
  have eq (i) : (P i).v.act = u i := Lifts.view_act (u i) (hu i)
  have lab : PermList Γ (fun i => (s i).map (P i).v.act) := by
    apply Word.congr hl
    intro i
    exact congrArg (Codec.permutation (d i)).list.put
      (congrArg (fun f : (t i).G →* Perm (d i) => (s i).map f) (eq i).symm)
  have endpt : Scan.Table Γ (fun i => (P i).v.act (g i)) := by
    apply Word.congr hg
    intro i
    exact congrArg (Codec.permutation (d i)).put (DFunLike.congr_fun (eq i).symm (g i))
  let m := fun i => (s i).length
  have group := Atom.Probe.entries (l := s) (f := fun i => u i) hl hd
  have inputs := (h.liftFin m).raw (fun z => hs z.1) (fun z => (s z.1).get z.2)
    hw (hd.liftFin m) (fun z => u z.1) (fun z => hu z.1) group
  have w := Lifts.signed P hv hd s top lab raw (fun i => (t i).raw_valid (hs i))
    inputs g endpt
  apply h.space.pack
  apply w.congr
  intro i
  rw [Lifts.Space.op,Lifts.Space.matrix_rows]
  exact congrArg (operation (t i).b.2)
    (funext fun x => ((t i).evaluate (hs i) (u i) (hu i) (g i) x).symm)

theorem applySigned (x : ∀ i, (t i).T)
    (hx : Word Γ (fun i => vector (t i).b.2 (x i))) :
    Word Γ (fun i => vector (t i).b.2
      (push (x i) (((t i).signed (hs i)).lift (g i)).matrix)) :=
  h.space.eval _ (h.signed hs hd u hu s top hl hw g hg) x hx

end Screen

end GI.RAM.Auxiliary.SingleExponential.Components
