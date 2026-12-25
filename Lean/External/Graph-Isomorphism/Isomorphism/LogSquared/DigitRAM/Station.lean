module

public import Isomorphism.LogSquared.DigitRAM.Identify
public import Isomorphism.LogSquared.ProjectionRAM.Mapped
public import Isomorphism.LogSquared.ProjectionRAM.Send

@[expose] public section

/-! # Ordered points, local affine displacements and the marked point -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Tables.Fixed GI.LogSquared.Cyclic GI.FiniteAlgebra.Transport
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

structure Station where
  d : ℕ
  t : TopQuestion d
  m : ℕ
  p : ℕ
  prime : p.Prime

namespace Station
variable (s : Station)

abbrev J := s.t.J
abbrev width := Basis.width s.J s.m s.p
abbrev dim := s.t.q * s.width
abbrev points := s.t.points + s.t.points
abbrev W := aligned s.t s.m
abbrev source := Cyclic.source s.t s.m
abbrev fibre := layer s.J s.m s.p
abbrev E := numbering s.m s.p s.t s.prime
abbrev rank := Basis.rank s.J s.m s.p s.prime
abbrev act := encode s.t s.m s.p s.E
abbrev π := Basis.π s.J s.m s.p
abbrev get (i : Fin s.width) := (Basis.get s.J s.m s.p i).val

theorem project (i : Fin s.width) : s.π (s.get i) = (s.rank.symm i).val :=
  congrArg Subtype.val (Basis.get_project s.J s.m s.p s.prime i)

variable (a : s.W) (x : Fin s.t.q) (i : Fin s.width)

abbrev move := (Cyclic.move s.t s.m s.p a).base x

def shift := a.val.1.base x * s.get i * (a.val.2.base x)⁻¹
def target := s.rank (s.move a x (s.rank.symm i))

theorem hit (j : Fin s.width) :
    s.π (s.shift a x i) = s.π (s.get j) ↔ j = s.target a x i := by
  rw [shift,map_mul,map_mul,map_inv,project,project]
  change (s.move a x (s.rank.symm i)).val = (s.rank.symm j).val ↔ _
  rw [Subtype.val_inj,← Equiv.apply_eq_iff_eq s.rank,Equiv.apply_symm_apply]
  exact eq_comm

theorem point :
    s.act a (finProdFinEquiv (x,i)) =
      finProdFinEquiv (a.val.1.outer x, s.target a (a.val.1.outer x) i) := by
  let v : Space s.t s.m s.p := (x,s.rank.symm i)
  have e : finProdFinEquiv (x,i) = s.E v := by
    change _ = finProdFinEquiv (x,s.rank (s.rank.symm i))
    rw [Equiv.apply_symm_apply]
  rw [e]
  change s.E.permCongr ((Cyclic.action s.t s.m s.p).toPerm a) (s.E v) = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  change s.E (((Cyclic.move s.t s.m s.p a⁻¹)).outer⁻¹ x,
    (((Cyclic.move s.t s.m s.p a⁻¹)).base x)⁻¹ (s.rank.symm i)) = _
  rw [map_inv,Wreath.inv_outer,inv_inv,Wreath.inv_base,inv_inv]
  rfl

theorem marked (w : Fin s.dim) :
    colour s.t s.m s.p s.E w = true ↔ (finProdFinEquiv.symm w).2.val = 0 := by
  obtain ⟨⟨x,i⟩,rfl⟩ := s.E.surjective w
  rw [colour_iff]
  change i = 1 ↔ (finProdFinEquiv.symm (finProdFinEquiv (x,s.rank i))).2.val = 0
  rw [Equiv.symm_apply_apply,← Basis.first s.J s.m s.p s.prime,Fin.val_inj]
  exact s.rank.injective.eq_iff.symm

end Station

end GI.LogSquared.DigitRAM
end
