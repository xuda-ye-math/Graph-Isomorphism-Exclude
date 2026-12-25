module

public import Isomorphism.SingleExponential.Auxiliary.Access
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Solver
public import GIMachine.Quartic.Affine.Operators.Eval

@[expose] public section

/-!
# Two-copy tests without a faithful coefficient action

Evaluate each linear map from its images on the displayed basis. The
coefficient operator is bilinear, so it requires two such evaluations.
The unit calculation keeps the original multiplication and identity,
even when distinct algebra coordinates act as the same operator.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.FiniteAlgebra MulOpposite Module GI.Auxiliary.SingleExponential
open First.Quartic.Inflation.Affine.Mixed

variable {α : Type} {Γ : Context α} {x : α → Job}

theorem applyBasis {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V W : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)]
    (a : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i))
    (cs : ∀ i, List (W i →ₗ[ZMod (p i)] ZMod (p i)))
    (T : ∀ i, V i →ₗ[ZMod (p i)] W i) (v : ∀ i, V i)
    (hp : Num Γ p) (hn : Num Γ n) (hc : Num Γ (fun i => (cs i).length))
    (hT : Word (Γ.bindFin n) (fun z => Elimination.row (cs z.1) (T z.1 (a z.1 z.2))))
    (hv : Word Γ (fun i => Elimination.row (Coordinates.fromBasis (a i)).tests (v i))) :
    Word Γ (fun i => Elimination.row (cs i) (T i (v i))) := by
  let l := fun i => List.finRange (n i)
  let k := fun i => (l i).length
  have hk : Num Γ k := hn.congr fun _ => List.length_finRange.symm
  let m : (Σ i, Fin (k i)) → Σ i, Fin (n i) := fun z => ⟨z.1,(l z.1).get z.2⟩
  have entries : Word (Γ.bindFin k) (fun z =>
      Elimination.row (cs z.1) (T z.1 (a z.1 ((l z.1).get z.2)))) := by
    apply hT.pull m id
    rintro (_|j) z
    · change ones (z.2.val+1) = ones (((l z.1).get z.2).val+1)
      simp only [l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
    rfl
  have r := Elimination.map_rows (p := p) (V := W) (l := l) (cs := cs)
    (fun i j => T i (a i j)) hk entries
  apply Operators.eval (fun i => Coordinates.fromBasis (a i)) cs T v hp
    (Nonunit.basis_width a hn) hc (Nonunit.basis_rows a hp hn) _ hv
  exact r.congr fun _ => congrArg (Elimination.rows _) List.map_map.symm

namespace Job

variable (j : Job)

abbrev rep := GI.Position.Batches.Context.coeffAction (ZMod j.p) j.C j.V
abbrev atVector (v : j.V) := (LinearMap.applyₗ v).comp j.rep.toLinearMap
abbrev moved (g : j.G) := j.q.D.movedRows j.q.source g

abbrev unit (g : j.G) : UnitRAM.Job where
  p := j.p
  A := j.Cᵐᵒᵖ
  V := j.V
  m := j.q.m
  n := j.q.n
  a := j.a
  b := j.q.b
  ρ := j.rep
  rs := j.moved g
  ts := j.q.target

theorem unit_eq (g : j.G) : (j.unit g).reply = j.probe g := by
  have eq : ∀ (o : Option j.Cᵐᵒᵖ) (h : ∀ u ∈ o, IsUnit u),
      (o.pmap (p := IsUnit) (fun u hu => withInverse j.q.a u.unop hu.unop) h).map
        (fun a => op a.val) = o := by
    rintro (_|u) _ <;> rfl
  exact congrArg (Elimination.result j.cs) (eq _ _).symm

end Job

namespace Access

variable (h : Access Γ x)
include h

theorem width : Num Γ (fun i => (x i).columns.length) :=
  Nonunit.basis_width (fun i => (x i).q.b) h.dimension

theorem action (g : ∀ i, (x i).G) (v : ∀ i, (x i).V)
    (hg : Scan.Table Γ (fun i => (x i).u (g i)))
    (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).row ((x i).q.D.action.act (g i) (v i))) := by
  let n := fun i => (x i).q.n
  exact applyBasis (fun i => (x i).q.b) (fun i => (x i).columns)
    (fun i => ((x i).q.D.action.act (g i)).toLinearMap) v h.algebra.prime h.dimension h.width
    ((h.liftFin n).act (fun z => g z.1) Sigma.snd (hg.liftFin n) (Num.finIndex Γ n)) hv

theorem atColumn (u : ∀ i, (x i).Cᵐᵒᵖ) (r : ∀ i, Fin (x i).q.n)
    (hu : Word Γ (fun i => Elimination.row (x i).cs (u i)))
    (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => (x i).row ((x i).rep (u i) ((x i).q.b (r i)))) := by
  let m := fun i => (x i).q.m
  exact applyBasis (fun i => (x i).a) (fun i => (x i).columns)
    (fun i => (x i).atVector ((x i).q.b (r i))) u h.algebra.prime h.algebra.size h.width
    ((h.liftFin m).coeff Sigma.snd (fun z => r z.1) (Num.finIndex Γ m) (hr.liftFin m)) hu

theorem coefficient (u : ∀ i, (x i).Cᵐᵒᵖ) (v : ∀ i, (x i).V)
    (hu : Word Γ (fun i => Elimination.row (x i).cs (u i)))
    (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).row ((x i).rep (u i) (v i))) := by
  let n := fun i => (x i).q.n
  exact applyBasis (fun i => (x i).q.b) (fun i => (x i).columns)
    (fun i => (x i).rep (u i)) v h.algebra.prime h.dimension h.width
    ((h.liftFin n).atColumn (fun z => u z.1) Sigma.snd (hu.liftFin n) (Num.finIndex Γ n)) hv

theorem moved (g : ∀ i, (x i).G) (hg : Scan.Table Γ (fun i => (x i).u (g i))) :
    Word Γ (fun i => (x i).rows ((x i).moved (g i))) := by
  let l := fun i => (x i).q.source
  let m := fun i => (l i).length
  have v := Elimination.all_rows (cs := fun i => (x i).columns) (xs := l) h.width h.source
  exact Elimination.map_rows (cs := fun i => (x i).columns) (l := l)
    (fun i => (x i).q.D.action.act (g i)) (Elimination.count h.source)
    ((h.liftFin m).action (fun z => g z.1) (fun z => (l z.1).get z.2) (hg.liftFin m) v)

theorem test (g : ∀ i, (x i).G) (hg : Scan.Table Γ (fun i => (x i).u (g i))) :
    Word Γ (fun i => (x i).probe (g i)) := by
  have w : UnitRAM.Input Γ (fun i => (x i).unit (g i)) := by
    refine ⟨h.algebra,h.dimension,h.moved g hg,h.target,?_⟩
    intro β Δ e k he u v hu hv
    exact (h.pull e k he).coefficient u v hu hv
  exact (UnitRAM.serves w).congr fun i => (x i).unit_eq _

theorem tests : Tests Γ x := by
  intro β Δ e k he
  exact (h.pull e k he).test

end Access
end GI.RAM.Auxiliary.SingleExponential
