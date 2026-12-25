module

public import GIMachine.Auxiliary.SingleExponential.Components.Lift.Chain
public import GIMachine.Auxiliary.SingleExponential.Central.Problem
public import GITheory.Auxiliary.SingleExponential.Components.Refresh

@[expose] public section

/-!
# A replacement section from generator matrices

Run the stabilizer chain in the group of allowed pairs. The target
permutation is a label only. No matrix for that label is needed.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components.Lift

open Formula First First.Atom First.Image First.Labels Quartic Quartic.Aligned.Common

open Module GI.Auxiliary.Residue GI.Faithful GI.FiniteAlgebra

variable {p n d : ℕ} [Fact p.Prime] {G W : Type} [Group G] [DecidableEq G]
    [Ring W] [Algebra (ZMod p) W] [Finite W]
    (u : G →* Perm d) (hu : Function.Injective u) (b : Basis (Fin n) (ZMod p) W)
    (P : Family (ZMod p) G W)

abbrev model : Model where
  v := Lifts.view u hu
  E := P.lifts
  down := (MonoidHom.fst _ _).comp P.lifts.subtype
  tag t := Elimination.row (Coordinates.fromBasis b).tests t.val.2.val
  cap := (Coordinates.fromBasis b).tests.length + 1 + (Coordinates.fromBasis b).tests.length * p
  bound t := Coeff.vector_length (Coordinates.fromBasis b).tests (fun c => c t.val.2.val)

def pair (g : G) : P.lifts := ⟨(g,P.lift g),P.base g⟩

variable (l : List G)

theorem projected : (model u hu b P).project (l.map (pair P)) = l := by
  rw [Model.project,List.map_map]
  exact List.map_id _

def value (g : G) : Wˣ :=
  ((model u hu b P).lift (l.map (pair P)) g).val.2

theorem allowed (hl : listGroup l = ⊤) (g : G) : P.allows g (value u hu b P l g) := by
  let M := model u hu b P
  let t := M.lift (l.map (pair P)) g
  have hm : g ∈ listGroup (M.project (l.map (pair P))) := by
    rw [projected]
    exact (show g ∈ listGroup l from hl.symm ▸ Subgroup.mem_top g)
  have h : t.val.1 = g := M.lift_eq _ _ hm
  exact (congrArg (fun z => P.allows z t.val.2) h).mp t.property

end GI.RAM.Auxiliary.SingleExponential.Components.Lift
