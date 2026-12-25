module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Data
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Canonical.Lists

@[expose] public section

/-!
# Changing between field entries and the scalar-major prime matrix
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


open Cell

namespace Cell

variable (x : Cell)

abbrev coords := Coordinates.fromBasis x.vectors
abbrev bits (v : x.V) := Elimination.row x.coords.tests v
abbrev expand (T : x.V ≃ₗ[x.F] x.V) := T.restrictScalars (ZMod x.p)
abbrev columns (T : x.V ≃ₗ[x.F] x.V) :=
  Elimination.rows x.coords.tests (x.coords.gens.map (x.expand T))

theorem unit_repr (j : Fin x.n) (q : Fin x.width) :
    x.vectors.repr (x.D.basis j) q =
      if j.val = q.modNat.val then x.e.repr 1 q.divNat else 0 := by
  rw [x.coordinate_at,Basis.repr_self,Finsupp.single_apply]
  simp only [Fin.val_inj]
  by_cases e : j = q.modNat <;> simp [e]

theorem expanded_at (T : x.V ≃ₗ[x.F] x.V) (j q : Fin x.width) :
    x.vectors.repr (x.expand T (x.vectors j)) q =
      x.e.repr (x.e j.divNat * x.D.basis.repr (T (x.D.basis j.modNat)) q.modNat) q.divNat := by
  change x.vectors.repr (T (x.vectors j)) q = _
  rw [x.coordinate_at,x.vector_at,map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul]

end Cell

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Cell}

namespace Dimensions

variable (d : Dimensions Γ x)
include d


theorem basis (j : ∀ i, Fin (x i).n) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).bits ((x i).D.basis (j i))) := by
  let n := fun i => (x i).width
  have e := d.liftFin n
  obtain ⟨ha,hb⟩ := e.pair Sigma.snd (Num.finIndex Γ n)
  have hc := field (x := x ∘ Sigma.fst) (fun _ => 1) e.fieldData.one (fun z => z.2.divNat) ha
  apply pack_residues (k := n) (p := fun i => (x i).p) (V := fun i => (x i).V)
    (fun i => (x i).vectors) (fun i => (x i).D.basis (j i)) d.width
  exact (Coeff.iteEq (hj.liftFin n) hb hc (Coeff.zero _ _)).congr
    fun z => ((x z.1).unit_repr (j z.1) z.2).symm

theorem recover (v : ∀ i, (x i).V) (hv : Word Γ (fun i => (x i).bits (v i)))
    (j : ∀ i, Fin (x i).n) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).coordinate (v i) (j i)) := by
  let k := fun i => (x i).k
  let g := fun z : Σ i, Fin (k i) => finProdFinEquiv (z.2,j z.1)
  have hg : Num (Γ.bindFin k) (fun z => (g z).val) :=
    (hj.liftFin k).add ((d.n.liftFin k).mul (Num.finIndex Γ k))
  have a := basis_residue (Γ := Γ.bindFin k) (p := fun z => (x z.1).p)
    (V := fun z => (x z.1).V) (n := fun z => (x z.1).width)
    (c := fun z => (x z.1).vectors) (v := fun z => v z.1)
    (hv.liftFin k) (r := g) hg
  apply pack_residues (k := k) (p := fun i => (x i).p) (V := fun i => (x i).F)
    (fun i => (x i).e) (fun i => (x i).D.basis.repr (v i) (j i)) d.fieldData.size
  apply a.congr
  intro z
  simp only [vectors,Basis.repr_reindex_apply,g,k,Equiv.symm_apply_apply,Basis.smulTower_repr]

end Dimensions

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

