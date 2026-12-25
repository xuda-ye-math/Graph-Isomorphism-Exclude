module

public import GIReduce.Auxiliary.SingleExponential.Layers.Tower

@[expose] public section

/-!
# The actual pair returned by a successful diagonal comparison

Both the normalized target and the chosen source motion are defined
using the pair selected by the corresponding successful solve.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM.Level

open Module GI.FiniteAlgebra GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Layers

variable {F M G H : Type*} [Field F] [Ring M] [Algebra F M] [Group G] [Group H]
    (E : Family F G M) (B : Family F H M) (u : Mˣ)
    [Finite M] [DecidableEq F] {p k n m l : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F M)
    (x : Basis (Fin m) F E.coeff) (y : Basis (Fin l) F B.coeff)
    (i : ℕ) (all : Covered E B u (i+1))

theorem solved_origin :
    E.solve B u (layer E B i).before 1 d
      (Layer.System.currentBasis (L := layer E B i) d b).2 x y =
      some ((origin E B u d b x y i all).left,(origin E B u d b x y i all).right) := by
  have e := (E.solve_iff B u (layer E B i).before 1 d
    (Layer.System.currentBasis (L := layer E B i) d b).2 x y).mpr (all 1)
  simp only [origin,Family.origin]
  exact (Option.some_get e).symm

theorem target_val :
    (target E B u d b x y i all).u.val =
      ((origin E B u d b x y i all).right.val * u.val) *
        ((origin E B u d b x y i all).left⁻¹).val := rfl

theorem solved_motion (a : G × H) :
    E.solve B 1 (layer E B i).before a d
      (Layer.System.currentBasis (L := layer E B i) d b).2 x y =
      some ((layer E B i).P ((lifts E B u d b x y i all).choose a),
        (layer E B i).B ((lifts E B u d b x y i all).choose a)) := by
  have h := (system E B i).identity (target E B u d b x y i all)
    (aligned E B u d b x y i all) a
  have e := (E.solve_iff B 1 (layer E B i).before a d
    (Layer.System.currentBasis (L := layer E B i) d b).2 x y).mpr h
  simp only [lifts,Layer.System.start,Layer.System.lifts,Layer.System.choose,
    Layer.System.make,Layer.P,Layer.B,MonoidHom.comp_apply,Subgroup.coe_subtype,
    MonoidHom.coe_fst,MonoidHom.coe_snd,system]
  exact (Option.some_get e).symm

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM.Level
