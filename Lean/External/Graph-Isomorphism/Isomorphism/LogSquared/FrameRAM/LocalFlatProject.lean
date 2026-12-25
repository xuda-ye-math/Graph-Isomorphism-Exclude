module

public import Isomorphism.LogSquared.FrameRAM.LocalFlatLattice

@[expose] public section

/-! # Sums and unique projections by a vector scan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}

open Submodule
namespace Known
variable (d : Read Γ a) (u : Known Γ U) (v : Known Γ D)
include d u v

theorem pair (hx : Column Γ x) : Num (Γ.bindFin fun i => (a i).degree)
    (fun z => bit ((a z.1).vectors.rows.get z.2 ∈ U z.1 ∧
      x z.1 - (a z.1).vectors.rows.get z.2 ∈ D z.1)) := by
  let n := fun i => (a i).degree
  have k : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hy := numbered (Γ := Γ) (fun i => (a i).vectors)
  exact bit_and (u.mem k _ hy) (v.mem k _ ((d.lift n).sub (x := fun z : Σ i, Fin (n i) => x z.1)
    (y := fun z : Σ i, Fin (n i) => (a z.1).vectors.rows.get z.2) (hx.liftFin n) hy))

theorem sup : Known Γ (a := a) (fun i => U i ⊔ D i) := by
  constructor
  intro β Δ e inc x hx
  apply (anyRow (fun i => (a (e i)).vectors) (d.pull inc).degree
    (fun i y => y ∈ U (e i) ∧ x i - y ∈ D (e i))
    (pair (d.pull inc) (u.pull inc) (v.pull inc) (x := x) hx)).congr
  intro i
  apply congrArg bit
  apply propext
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y,hy,hz⟩
    exact ⟨y,hy,_,hz,add_sub_cancel _ _⟩
  rintro ⟨y,hy,z,hz,e⟩
  exact ⟨y,hy,by rw [← e,add_sub_cancel_left]; exact hz⟩

theorem complement : Num Γ (fun i => bit (IsCompl (U i) (D i))) :=
  (bit_and (disjoint d u v) (full d (sup d u v))).congr fun _ =>
    congrArg bit (propext (by rw [isCompl_iff,codisjoint_iff]))

theorem project (hc : ∀ i, IsCompl (U i) (D i)) (hx : Column Γ x) :
    Column Γ (a := a) (fun i => (U i).projection (D i) (hc i) (x i)) := by
  apply row (L := fun i => (a i).vectors) d.degree
  apply (pair d u v (x := x) hx).congr
  intro z
  apply congrArg bit
  apply propext
  constructor
  · rintro ⟨hy,hz⟩
    rw [← projection_apply_eq_zero_iff (hc z.1),map_sub,
      projection_apply_of_mem_left (hc z.1) hy,sub_eq_zero] at hz
    exact hz
  · intro hz
    rw [← hz]
    exact ⟨projection_apply_mem _ _,by
      rw [← projection_apply_eq_zero_iff (hc z.1),map_sub,
        projection_apply_of_mem_left (hc z.1) (projection_apply_mem _ _),sub_self]⟩

end Known
end Local

end Node

end GI.LogSquared.FrameRAM
end
