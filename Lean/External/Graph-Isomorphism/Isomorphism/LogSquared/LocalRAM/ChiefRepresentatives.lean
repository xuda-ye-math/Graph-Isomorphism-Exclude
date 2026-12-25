module

public import GIMachine.Quartic.Affine.Nonprincipal.Head
public import GIMachine.First.Image.Saturation
public import GIMachine.First.Affine.Chart.Seed.Stages
public import Isomorphism.LogSquared.LocalRAM.TableBranches

@[expose] public section

/-! # The ordered chief-section transversal at a readable cap -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

namespace Refinement

open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
open GI.RAM.First.Affine.Chart.Seed
open GI.LogSquared.Wide.BuildChain GI.ChiefStep
variable {α : Type} {Γ : Formula.Context α} (v : α → Atom.View)
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (B U : ∀ i, Level (v i))
    (hn : Num Γ (fun i => (v i).n))
    (hg : PermList Γ (fun i => (s i).map (v i).act))
    (hb : Given Γ v B) (hu : Given Γ v U)

section One
variable (w : Atom.View) (A Z : Level w)

theorem same (g t : w.G) :
    w.act g * (w.act t)⁻¹ ∈ listGroup (A.gens.map w.act) ↔
    (Transversal.right A.group).act 1 g = (Transversal.right A.group).act 1 t := by
  rw [← map_inv,← map_mul,listGroup_map,Subgroup.mem_map_iff_mem w.faithful,A.generated,
    Transversal.right_one,Transversal.right_one,← div_eq_mul_inv]
  exact QuotientGroup.eq_iff_div_mem.symm

variable [Finite w.G]
theorem reps (h : A.group ≤ Z.group) (c : ℕ)
    (hc : BuildChain.width w.D A Z ≤ c) :
    let := membership w.D A
    limited (Transversal.right A.group) 1 Z.gens c c =
      (representatives w.D A Z h).reps := by
  let := membership w.D A
  let n := BuildChain.width w.D A Z
  have hlen (k : ℕ) : (Sift.stages (Transversal.right A.group) 1 Z.gens k).length ≤ n :=
    (Transversal.list_length (B := A.group) Z.gens Z.generated k).trans
      (width_eq w.D A Z h).ge
  have exactSize : (Sift.stages (Transversal.right A.group) 1 Z.gens n).length = n :=
    (representatives w.D A Z h).length.trans (width_eq w.D A Z h).symm
  exact (limited_eq _ _ _ _ _ ((hlen c).trans hc)).trans
    (Image.stable _ _ _ ((hlen (n+1)).trans_eq exactSize.symm) hc).symm

end One

end Refinement

end GI.LogSquared.Wide.Wire.TablesRun
end
