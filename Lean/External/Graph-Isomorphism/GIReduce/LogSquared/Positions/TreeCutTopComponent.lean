module

public import GIReduce.LogSquared.Positions.TreeCutTopBlock

@[expose] public section

/-!
# Pure orbit lifting supplies the missing component laws
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections MulOpposite
variable {C F G : Type} [Ring C] [Field F] [Group G] [Algebra F C] [Module.Finite F C]
    (M : Layer Cᵐᵒᵖ F G)
variable [Finite F] [Finite G]
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {J : Type}
variable (b : J → BlockForm p G) (D : ChartData M b) [DecidableEq J]
variable (w : bandFibre M)

theorem block_kernel (i : J) (m n : RowsOf (b i)) :
    n ∈ pureOrbit m ↔ ∃ k ∈ (forgetCorrection M).ker, (blockAction M b D i).act m k = n := by
  rw [column_orbit,← D.corner i]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨k,hk,e,_⟩ := factor_extend M D.π D.onto D.rad D.o (rowAt M b D) (fun _ => columnEffect) D.mul D.σ D.hσ
      (formula b) D.rep (takeOne M b D) (take_right M b D) i a ha
    exact ⟨k,hk,e m⟩
  rintro ⟨k,hk,rfl⟩
  obtain ⟨a,ha,e⟩ := factor_project M D.π D.o (rowAt M b D) (fun _ => columnEffect) D.mul D.σ D.hσ
      (formula b) D.rep (takeOne M b D) (take_right M b D) k hk i
  exact ⟨a,ha,(e m).symm⟩

def fromForm (i : J) : Component p G where
  F := (b i).F
  e := (b i).e
  basis := (b i).basis
  V := (b i).V
  R := (b i).R
  W := (b i).W
  A := (b i).A
  u := (b i).u
  a := (b i).a
  d := (b i).d
  laws := image_laws _ _ _ _ (forgetCorrection M) D.σ D.hσ
    (blockAction M b D i) (block_rep M b D i) (block_kernel M b D i)
  m := rowAt M b D i (topRead M D.o (bandPoint M))
  n := rowAt M b D i (topRead M D.o w)

theorem form_isolates :
    Isolates (forgetCorrection M) (fromForm M b D w) (blockAction M b D) :=
  isolate_factor M D.π D.onto D.rad D.o (rowAt M b D) (fun _ => columnEffect) D.mul D.σ D.hσ
      (formula b) D.rep (takeOne M b D) (take_right M b D)

end Cut

end Mixed
end GI.LogSquared.Positions
end

