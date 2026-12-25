module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Uniform.Task

@[expose] public section

/-!
# Comparing costs at four numbered vertices
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.UniformRAM

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

namespace Task

abbrev VertexIndex (a : Task) := Fin a.V

abbrev agree (a : Task) (u v x y : a.VertexIndex) (t : Bool) (g : a.G) :=
  Uniform.agrees a.D (a.idx u) (a.idx v) (a.idx x) (a.idx y) a.n t g

end Task

theorem agreementBit (h : Given Γ a) (u v x y : ∀ i, (a i).VertexIndex)
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val))
    (hx : Num Γ (fun i => (x i).val)) (hy : Num Γ (fun i => (y i).val))
    (t : Bool) (g : ∀ i, (a i).G) (hg : Scan.Table Γ (fun i => (a i).q.u (g i))) :
    Num Γ (fun i => bit ((a i).agree (u i) (v i) (x i) (y i) t (g i))) := by
  let hf := fun i => (a i).hf
  let he := fun i => (a i).he
  let n := fun i => (a i).n
  have hn : Num Γ n := stageNum h hf he (fun i => (a i).bad)
  let val := costVal (q := fun i => (a i).q) hf he n t g
  apply (agreeAt h hf he n hn val (costVal_word h hf he n hn t g hg) u v x y hu hv hx hy).congr
  intro i
  apply congrArg bit
  apply propext
  refine forall_congr' fun ha => forall_congr' fun hb => ?_
  let B := (qVBasis (a i).q ((a i).idx (v i))).2
  exact ⟨fun e => Units.ext (vector_injective B e),
    fun e => congrArg (fun z => vector B z) (congrArg Units.val e)⟩

theorem costBit (h : Given Γ a) (x : ∀ i, (a i).Pair) (v : Shown Γ x)
    (t : Bool) (g : ∀ i, (a i).G) (hg : Scan.Table Γ (fun i => (a i).q.u (g i))) :
    Num Γ (fun i => bit ((((a i).D.arc (x i).2.1).cost t (g i)) =
      ((a i).D.arc (x i).2.2).cost t (g i))) := by
  refine (agreementBit h (fun i => (a i).idx.symm (x i).1.1)
    (fun i => (a i).idx.symm (x i).1.2)
    (fun i => (a i).idx.symm (x i).2.1.val)
    (fun i => (a i).idx.symm (x i).2.2.val)
    v.left v.right v.first v.second t g hg).congr fun i => ?_
  exact congrArg bit (propext (Uniform.agrees_at (a i).D (x i) (a i).idx t (g i)))

theorem badBit (h : Given Γ a) (u v x y : ∀ i, (a i).VertexIndex)
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val))
    (hx : Num Γ (fun i => (x i).val)) (hy : Num Γ (fun i => (y i).val)) :
    Num Γ (fun i => bit (BadQuad (a i).N (a i).D (a i).q.gens (a i).n
      ((a i).idx (u i)) ((a i).idx (v i)) ((a i).idx (x i)) ((a i).idx (y i)))) := by
  have one : Scan.Table Γ (fun i => (a i).q.u 1) :=
    (Scan.Table.identity h.degree).congr fun i => congrArg _ (map_one (a i).q.u).symm
  have target := agreementBit h u v x y hu hv hx hy true (fun _ => 1) one
  let l := fun i => (a i).q.gens
  let π := fun i => (a i).q.u
  let n := fun i => (l i).length
  have count := Atom.Probe.count (l := l) (f := fun i => π i) h.labels
  have gens := Atom.Probe.entries (l := l) (f := fun i => π i) h.labels h.degree
  let g := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  have neg : Scan.Table (Γ.bindFin n) (fun z => π z.1 (g z)⁻¹) :=
    (gens.inv (h.degree.liftFin n)).congr fun z => congrArg _ (map_inv _ _).symm
  have step := agreementBit (Γ := Γ.bindFin n) (a := fun z => a z.1)
    (h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩)
    (fun z => u z.1) (fun z => v z.1) (fun z => x z.1) (fun z => y z.1)
    (hu.liftFin n) (hv.liftFin n) (hx.liftFin n) (hy.liftFin n) false
  have source := allFin (Γ := Γ) (k := n)
    (P := fun i k => (a i).agree (u i) (v i) (x i) (y i) false ((l i).get k) ∧
      (a i).agree (u i) (v i) (x i) (y i) false ((l i).get k)⁻¹)
    count (bit_and (step g gens) (step (fun z => (g z)⁻¹) neg))
  exact (bit_not (bit_and target source)).congr fun i =>
    congrArg bit (propext (Uniform.bad_iff (a i).D _ _ _ _ (l i)).symm)

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.UniformRAM
