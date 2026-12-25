module

public import Isomorphism.LogSquared.TablePacket
public import GIReduce.LogSquared.Explicit.Strings
public import GITheory.Table.Alignment

@[expose] public section

/-!
# A visible table on the original cover

Close each lifted cell separately before matching. The pullback
identity holds even for zero rows and nonfaithful row actions.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit
open GI.Faithful GI.Vector.Homogeneous.Terminal
variable {v n d : ℕ} {c : Cover (Fin v)}

variable (ρ : RightAction c.denote (Fin n)) (u : Fin n → Fin n → Reply c)
    (law : Compatible ρ (fun i j => projected c (u i j)))

theorem cells :
    Tables.entries (fun i j => close c (u i j)) =
      pullTable c.project (fun i j => projected c (u i j)) :=
  funext fun i => funext fun j => (close_exact c (u i j)).1

def lifted : Tables.Input c.group where
  rows := n
  action := ρ.comap c.project
  cell i j := close c (u i j)
  compatible := by rw [cells]; exact law.pull _

theorem lifted_exact :
    (lifted ρ u law).solutions =
      c.project ⁻¹' Matches ρ (fun i j => projected c (u i j)) := by
  simp only [Tables.Input.solutions,lifted,cells,matches_pull]

theorem lifted_visible : Visible c.project (lifted ρ u law) where
  fixed := by
    intro g hg
    apply ((ρ.comap c.project).ker_iff_fixed g).mpr
    intro i
    change ρ.act i (c.project g) = i
    rw [MonoidHom.mem_ker.mp hg,ρ.act_one]
  stable := by
    intro (i : Fin n) (j : Fin n) z hz
    change close c (u i j) = some z at hz
    have he := close_exact c (u i j)
    rw [hz] at he
    rw [c.ker_project]
    exact he.success.2.2.1

theorem lifted_short (i j : Fin n) (z : GeneratorCoset c.group)
    (hz : (lifted ρ u law).cell i j = some z) :
    z.generators.length ≤ (v+1)^2 :=
  (close_exact c (u i j)).2 z hz

end GI.LogSquared.Explicit
end
