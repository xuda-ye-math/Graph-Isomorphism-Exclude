module

public import Isomorphism.LogSquared.MatchRAM.Center

@[expose] public section

/-! # Computing the inner action without a supplied center -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {d : α → Presentation}

theorem element (n : Num Γ (fun i => (d i).n))
    (g : PermList Γ (fun i => (d i).rows.map (d i).act))
    (x : ∀ i, (d i).G) (h : Scan.Table Γ (fun i => (d i).act (x i))) :
    Scan.Table Γ (fun i => conjugate (d i) (x i)) := by
  let k := fun i => (d i).n
  have e := Atom.Probe.entries (n := k) (l := fun i => (d i).rows)
    (f := fun i => ⇑(d i).act) g n
  have t := ((h.liftFin k).mul e (n.liftFin k)).mul ((h.inv n).liftFin k) (n.liftFin k)
  apply Scan.table n
  apply firstFin (n := fun z : Σ i, Fin (k i) => k z.1)
    (p := fun z j => (d z.1).act ((d z.1).rows.get j) =
      (d z.1).act (x z.1 * (d z.1).rows.get z.2 * (x z.1)⁻¹)) (n.liftFin k)
  · let l := fun z : Σ i, Fin (k i) => k z.1
    have u := Atom.Probe.entries (Γ := Γ.bindFin k) (n := fun z => k z.1) (l := fun z => (d z.1).rows)
      (f := fun z => ⇑(d z.1).act) (g.liftFin k) (n.liftFin k)
    apply (QuarticProjection.equal ((n.liftFin k).liftFin l) u (t.liftFin l)).congr
    intro z
    simp only [map_mul,map_inv]
  · intro z
    exact congrArg (d z.1).act ((d z.1).rank.symm_apply_apply _)
  · intro z j hj he
    have eq := (d z.1).faithful he
    exact hj.ne (congrArg Fin.val ((d z.1).rank.symm_apply_eq.mp eq))

end GI.LogSquared.Wide.Wire.MatchPlay
end
