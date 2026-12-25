module

public import Isomorphism.LogSquared.AlphabetRAM.Roster

@[expose] public section

/-! # Locating the image of an element by membership in the denominator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.Alphabet
open GI.LogSquared.QuotientChief
open GI.LogSquared.Wide.Wire.CoordinatePlay (large)
open GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m k : ℕ} (c : Cover (Fin m))


namespace Elements

open GI.LogSquared.Wide.BuildChain GI.Tables.Fixed
open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

theorem equal (x y : c.group) :
    c.group.subtype x * (c.group.subtype y)⁻¹ ∈ listGroup (c.relations.map c.group.subtype) ↔
    c.project x = c.project y := by
  rw [← map_inv,← map_mul,listGroup_map,Subgroup.mem_map_iff_mem c.group.subtype_injective,
    c.denominator_generated,← div_eq_mul_inv]
  exact QuotientGroup.eq_iff_div_mem.symm

variable {α β : Type} {Γ : Context α} {Δ : Context β} {n q : α → ℕ}
    {u : ∀ i, Cover (Fin (n i))} {v : ∀ i, Cover (Fin (q i))}

theorem position (x : Explicit.Wire.Given Γ u)
    (hr : PermList Γ (fun i => (reps (u i)).map (u i).group.subtype))
    (g : ∀ i, (u i).group) (hg : Scan.Table Γ (fun i => (u i).group.subtype (g i))) :
    Num Γ (fun i => ((index (u i)).symm ((u i).project (g i))).val) := by
  let b := fun i => (reps (u i)).length
  have d : Num Γ b := Atom.Probe.count (l := fun i => reps (u i))
    (f := fun i => (u i).group.subtype) hr
  refine firstFin d (p := fun i j => index (u i) j = (u i).project (g i)) ?_
    (fun i => (index (u i)).symm ((u i).project (g i))) (fun i => Equiv.apply_symm_apply _ _) ?_
  · have z : Explicit.Wire.Given (Γ.bindFin b) (fun j => u j.1) :=
      ⟨x.degree.liftFin b, x.gens.liftFin b, x.relations.liftFin b⟩
    have t := atIndex z (hr.liftFin b) (fun j => j.2) (Num.finIndex Γ b)
    apply (z.relations.member (t.mul ((hg.liftFin b).inv z.degree) z.degree) z.degree).congr
    intro j
    exact congrArg bit (propext (equal (u j.1) _ _))
  intro i j hj he
  exact hj.ne (congrArg Fin.val ((Equiv.eq_symm_apply _).mpr he))

end Elements

end GI.LogSquared.Alphabet
end
