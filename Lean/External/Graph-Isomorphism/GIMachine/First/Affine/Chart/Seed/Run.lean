module

public import GIMachine.First.Affine.Chart.Seed.Transport
public import GIMachine.First.Atom.General.Node

@[expose] public section

/-!
# Computing the seed of a simple factor

Run the quotient atom search on the upper subgroup and its given
relations. The selected ambient element and the lower generators then
determine the exact normal closure used by the coordinate algorithm.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Seed

open Formula Image GI.Tables GI.Tables.Fixed

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {H : α → Type} [∀ i, Group (H i)]
    (solve : Atom.General.Selecting)

include solve in
theorem sectionRun (u : ∀ i, Joint.Section (d i) (s i) (H i)) (hn : Num Γ s)
    (hl : PermList Γ (fun i => (u i).factor.lower.map (u i).base.action))
    (hu : PermList Γ (fun i => (u i).factor.upper.map (u i).base.action)) :
    Scan.Table Γ (fun i => (u i).upperBase.action (u i).seed.g) ∧
      PermList Γ (fun i => (u i).seed.gens.map (u i).upperBase.action) := by
  let v := fun i => upperView (u i)
  let T := fun i => ↥(u i).S
  let : ∀ i, Nontrivial (T i) := fun i =>
    (Subgroup.nontrivial_iff_ne_bot (u i).S).mpr (u i).factor.chief.section_minimal.nontrivial
  have up : PermList Γ (fun i => (u i).upperBase.gens.map (v i).act) := by
    apply Word.congr hu
    intro i
    simp only [v, upperAct]
    exact congrArg (Codec.permutation (s i)).list.put (upperMap (u i)).symm
  have low : PermList Γ (fun i => (u i).relations.map (v i).act) := by
    apply Word.congr hl
    intro i
    simp only [v, upperAct]
    exact congrArg (Codec.permutation (s i)).list.put (lowerMap (u i)).symm
  have sel := Atom.General.atom solve v (fun i => (u i).upperBase.gens)
    (fun i => (u i).upperBase.generated) (T := T) (fun i => (u i).project)
    (fun i => (u i).onto) (fun i => (u i).relations) (fun i => (u i).kernel_generated)
    hn up low
  have marker : Scan.Table Γ (fun i => (u i).upperBase.action (u i).seed.g) := by
    apply Word.congr sel
    intro i
    dsimp only [v]
    rw [upperAct]
    rfl
  exact ⟨marker, generators u (fun i => (u i).seed) hn hl hu marker⟩

include solve in
theorem runWith (z : α → Job) (h : Input Γ z) : Seeded Γ z := by
  obtain ⟨marker, root⟩ := sectionRun solve (fun i => (z i).step.context) h.data.size
    h.lower h.upper
  refine ⟨h,marker,?_⟩
  apply Word.congr root
  intro i
  exact congrArg (Codec.permutation (z i).x.b).list.put
    (List.map_map (l := (z i).w.gens) (f := (z i).U.group.subtype)
      (g := (z i).x.P.subtype)).symm

end GI.RAM.First.Affine.Chart.Seed
