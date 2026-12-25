module

public import Isomorphism.LogSquared.CoordinateRAM.PointImageMatch

@[expose] public section

/-! # The stabilizer of four ordered subsets from the original alphabet generators -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Vector.Source GI.RAM.First.Affine.Chart
open scoped _root_.Classical

namespace Support
variable {n : α → ℕ} (B : ∀ i, Fin 4 → Finset (Fin (n i)))
variable (J : ∀ i, Subgroup (Perm (n i))) (s : ∀ i, List (Perm (n i)))
    (hs : ∀ i, listGroup (s i) = J i)
    (hn : Num Γ n) (seen : Visible Γ B)
    (hl : Num Γ (fun i => Fintype.card (Atoms.Label (B i))))
    (hg : PermList Γ s)

include hn seen hl hg

theorem stabilizerList :
    PermList Γ (fun i => Atoms.generators (B i) (s i)) := by
  let f := fun i => MonoidHom.id (Perm (n i))
  have g : PermList Γ (fun i => (s i).map (f i)) := by
    apply Word.congr hg
    intro i
    simp [f]
  have z := (QuarticProjection.Cyclic.transversal (u := f)
    (ρ := fun i => Atoms.labels (B i)) (x := fun i => Atoms.base (B i))
    s hn hl (translates B hn seen) g).2
  apply Word.congr z
  intro i
  simp [f,Atoms.generators]

theorem members :
    PermList Γ (fun i => (Atoms.members (B i) (J i) (s i) (hs i)).map
      (Atoms.stabilizer (B i) (J i)).subtype) := by
  apply Word.congr (stabilizerList B s hn seen hl hg)
  intro i
  apply congrArg (Codec.permutation _).list.put
  dsimp only [Atoms.members,GI.FiniteAlgebra.Transport.asMembers]
  rw [List.map_map]
  symm
  exact List.attach_map_val (l := Atoms.generators (B i) (s i)) (f := id) |>.trans
    (List.map_id _)

end Support

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
