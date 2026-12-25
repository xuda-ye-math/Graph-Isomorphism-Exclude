module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Interface
public import GIMachine.Quartic.Affine.Principal.Below
public import GIMachine.Quartic.Affine.Nonprincipal.Section

@[expose] public section

/-!
# A representative in a strict interval of normal subgroups
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Service GI.Vector.Homogeneous.Split GI.Vector.Homogeneous.Terminal

namespace Step

open GI.ChiefStep GI.Vector.Affine.Search GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Homogeneous.Terminal.Radical

abbrev Level (v : Atom.View) := Node v.G (Fintype.card v.X)

variable {α : Type} {Γ : Context α} (v : α → Atom.View)
    (B U : ∀ i, Level (v i))

theorem chosen (strict : ∀ i, (B i).group < (U i).group)
    (hn : Num Γ (fun i => (v i).n))
    (hb : Nonprincipal.Given Γ v B) (hu : Nonprincipal.Given Γ v U) :
    Scan.Table Γ (fun i => (v i).act
      (locate (v i).D (B i) (U i) (strict i)).val) := by
  let w := fun i => (v i).restrict (U i).group
  let s := fun i => fullList (U i).group (U i).gens (U i).generated
  let t := fun i => GI.Service.liftList (U i).group (B i).gens
    ((B i).generated.le.trans (strict i).le)
  let T := fun i => sectionGroup (B i).group (U i).group
  let : ∀ i, Nontrivial (T i) := fun i => (B i).section_nontrivial (U i) (strict i)
  let φ := fun i => (QuotientGroup.mk' (B i).group).subgroupMap (U i).group
  have ht : ∀ i, listGroup (t i) = (φ i).ker := by
    intro i
    rw [show t i = GI.Service.liftList (U i).group (B i).gens
      ((B i).generated.le.trans (strict i).le) from rfl,liftList_eq,(B i).generated]
    dsimp only [φ]
    rw [Subgroup.ker_subgroupMap,QuotientGroup.ker_mk']
  have hs : PermList Γ (fun i => (s i).map (w i).act) := by
    apply Word.congr hu
    intro i
    exact congrArg (Codec.permutation (v i).n).list.put
      (Principal.upperGens_map (v i) (U i)).symm
  have hk : PermList Γ (fun i => (t i).map (w i).act) := by
    apply Word.congr hb
    intro i
    apply congrArg (Codec.permutation (v i).n).list.put
    exact ((List.map_map (l := t i) (g := (v i).act)
      (f := (U i).group.subtype)).symm.trans
      (congrArg (List.map (v i).act) (liftList_map (U i).group (B i).gens ((B i).generated.le.trans (strict i).le)))).symm
  exact Atom.General.atom Atom.General.select w s (fun _ => fullList_eq _ _ _)
    (T := fun i => ↥(T i)) φ (fun _ => MonoidHom.subgroupMap_surjective _ _) t ht hn hs hk

end Step

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical
