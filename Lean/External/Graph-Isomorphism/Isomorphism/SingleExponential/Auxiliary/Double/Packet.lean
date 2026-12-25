module

public import GIMachine.Auxiliary.SingleExponential.Double.Basis
public import Isomorphism.SingleExponential.Auxiliary.Double.Series

@[expose] public section

/-!
# One physical payload for a two-correction request

The generator table and the projective matrices use the same
compressed sublist. All columns refer to prime-field bases even
if the input vector space is over a larger field. A recursive
frame only changes its subgroup, tail and retained forest.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed

open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Job

variable (j : Job)

abbrev u : j.G →* Perm j.degree := Adaptive.action j.read

theorem faithful : Function.Injective j.u := Adaptive.faithful j.read

abbrev label (g : j.G) := (Codec.permutation j.degree).put (j.u g)
abbrev labels := (Codec.permutation j.degree).list.put (j.listed.map j.u)
abbrev lifts := series fun r : Fin j.listed.length => j.lift (j.listed.get r)

def scalarData := join (Codec.nat.put j.p) (join (Codec.nat.put j.k) j.fieldTable)
def vectors := join (j.vector j.q.source) (j.vector j.q.target)
def firstData := join j.leftTable (series j.left)
def secondData := join j.rightTable (series j.right)
def groupData := join j.labels j.lifts

def payload := join (join j.scalarData j.vectors)
  (join (join j.firstData j.secondData) j.groupData)

abbrev output (s : Procedure) := Solvable.reply j.u (s j).answer

abbrev volume := Adaptive.volume j.read j.env

theorem floor : 2 ≤ j.volume := Nat.le_add_left _ _

theorem bound : j.degree + 1 ≤ j.volume := by
  unfold volume Adaptive.volume degree
  omega

theorem characteristic : j.p + 1 ≤ j.volume := by
  unfold volume Adaptive.volume env
  omega

theorem dimension_le : j.dimension ≤ j.volume := by
  unfold dimension volume Adaptive.volume
  omega

theorem width : j.n ≤ j.volume := j.dimension_eq.ge.trans j.dimension_le

theorem extension_degree : j.k + 1 ≤ j.volume := by
  have le : j.k ≤ j.dimension := by
    rw [j.dimension_eq]
    exact Nat.le_mul_of_pos_left j.k j.positive
  unfold dimension volume Adaptive.volume at *
  omega

private theorem coefficient (r : ℕ) (hr : r - j.dimension^2 ≤ j.env) :
    r ≤ j.volume^4 := by
  have e : j.env ≤ j.volume := by
    unfold volume Adaptive.volume
    omega
  have s : r ≤ j.volume^3 :=
    (show r ≤ j.dimension^2 + j.env by omega).trans
      (Tables.Size.plus j.floor (Nat.pow_le_pow_left j.dimension_le 2) (Tables.Size.one e))
  exact Tables.Size.up j.floor s (by decide)

theorem first_size : j.m ≤ j.volume^4 := j.coefficient _ (by unfold m env; omega)
theorem second_size : j.l ≤ j.volume^4 := j.coefficient _ (by unfold l env; omega)

end Job

variable {α : Type} {Γ : Formula.Context α} {x : α → Job}

structure Display (Γ : Formula.Context α) (x : α → Job) : Prop where
  degree : Num Γ (fun i => (x i).degree)
  budget : Num Γ (fun i => 2 ^ (x i).degree)
  data : Word Γ (fun i => (x i).payload)

def Realizes (s : Procedure) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {x : α → Job}, Display Γ x →
    Word Γ (fun i => (x i).output s)

end GI.RAM.Auxiliary.SingleExponential.Double
