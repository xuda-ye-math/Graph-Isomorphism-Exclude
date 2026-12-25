module

public import GIMachine.Auxiliary.SingleExponential.Components.Lift.Family
public import GIMachine.Auxiliary.SingleExponential.Components.Lift.Sift
public import Isomorphism.SingleExponential.Auxiliary.Basis.Ring

@[expose] public section

/-!
# Matrix lifts on an arbitrary displayed permutation

Initialize the traversal directly from the two aligned input lists.
Products use the ambient multiplication table. Inverses are found
by solving left multiplication against the identity.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components.Lift

open Formula First First.Image GI.RAM.Quartic

open Module GI.Auxiliary.Residue GI.Faithful GI.FiniteAlgebra BasisRAM

variable {α : Type} {Γ : Context α} {p n d : α → ℕ} [∀ i, Fact (p i).Prime]
    {G W : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    (u : ∀ i, G i →* Perm (d i)) (hu : ∀ i, Function.Injective (u i))
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (W i)}
    (P : ∀ i, Family (ZMod (p i)) (G i) (W i)) (l : ∀ i, List (G i))
    (h : Nonunit.Visible Γ b) (hd : Num Γ d)
    (hl : PermList Γ (fun i => (l i).map (u i)))
    (hv : Word Γ (fun i => matrix (b i) ((l i).map fun g => ((P i).lift g).val)))

include h hd in
theorem operations : Operations Γ (fun i => model (u i) (hu i) (b i) (P i)) where
  degree := hd
  capacity := (h.width.add (Num.const Γ 1)).add (h.width.mul h.prime)
  one := h.one
  multiply inc x y := (h.weaken inc).mul (fun i => (x i).val.2.val) (fun i => (y i).val.2.val)
  invert inc x := BasisRAM.inverse (h.weaken inc) (fun i => (x i).val.2)

omit [∀ i, DecidableEq (G i)] [∀ i, Finite (W i)] in
include h hv in
theorem inputs : Word (Γ.bindFin fun i => (l i).length)
    (fun z => vector (b z.1) ((P z.1).lift ((l z.1).get z.2)).val) := by
  let k := fun i => (l i).length
  let c := fun i => (Coordinates.fromBasis (b i)).tests
  let f := fun i g (t : W i →ₗ[ZMod (p i)] ZMod (p i)) => t ((P i).lift g).val
  have hw : Word Γ (fun i => Coeff.matrix (l i) (c i) (f i)) := by
    apply hv.congr
    intro i
    simp only [matrix,axes,Elimination.rows,List.map_map]
    rfl
  exact Coeff.row (Γ := Γ.bindFin k) (xs := fun z => l z.1) (cs := fun z => c z.1)
    (f := fun z => f z.1) (i := Sigma.snd) (h.width.liftFin k) (hw.liftFin k) (Num.finIndex Γ k)

include h hl hv in
theorem initialized :
    Tagged Γ (fun i => model (u i) (hu i) (b i) (P i)) (fun i => (l i).map (pair (P i))) := by
  constructor
  · apply Word.congr hl
    intro i
    simp only [List.map_map,Model.label,Function.comp_def,model,
      Lifts.view_act]
    rfl
  · exact tags_map (M := fun i => model (u i) (hu i) (b i) (P i)) l (fun i => pair (P i))
      (hl.count.congr (fun _ => List.length_map _)) (inputs P l h hv)

include h hd hl hv in
theorem evaluate (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (u i) (g i))) :
    Word Γ (fun i => vector (b i) (value (u i) (hu i) (b i) (P i) (l i) (g i)).val) := by
  apply sift (operations u hu P h hd) (initialized u hu P l h hl hv) g
  apply Word.congr hg
  intro i
  exact congrArg (Codec.permutation (d i)).put
    (DFunLike.congr_fun (Lifts.view_act (u i) (hu i)).symm (g i))

end GI.RAM.Auxiliary.SingleExponential.Components.Lift
