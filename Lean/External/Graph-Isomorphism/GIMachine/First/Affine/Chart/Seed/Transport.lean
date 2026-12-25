module

public import GIMachine.First.Affine.Chart.Basic
public import GIMachine.First.Atom.View

@[expose] public section

/-!
# Ambient permutation tables for a chief section

The action on the upper group is the ambient action restricted to
that subgroup. The lower and upper generator lists retain their
order upon restriction, even when they contain duplicate entries.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Seed

open Formula Image GI.Tables GI.Tables.Fixed

section View

variable {H : Type} [Group H] {d s : ℕ} (u : Joint.Section d s H)

def upperView : Atom.View where
  G := u.U
  X := Fin s
  eqG := u.upperBase.injective.decidableEq
  D := u.domain
  n := s
  e := Equiv.refl _
  order := List.map_id _

theorem upperAct : (upperView u).act = u.upperBase.action := by
  change (Equiv.refl (Fin s)).permCongrHom.toMonoidHom.comp
    (RightAction.ofPerm u.upperBase.action).toPerm = _
  rw [RightAction.toPerm_ofPerm]
  rfl

theorem upperMap :
    u.upperBase.gens.map u.upperBase.action = u.factor.upper.map u.base.action := by
  change u.upperBase.gens.map (u.base.action ∘ u.U.subtype) = _
  rw [← List.map_map]
  exact congrArg (List.map u.base.action) (inside_map _ _ u.factor.high)

theorem lowerMap :
    u.relations.map u.upperBase.action = u.factor.lower.map u.base.action := by
  rw [Joint.Section.relations, List.map_map]
  change (inside u.B u.factor.lower u.factor.low).map (u.base.action ∘ u.B.subtype) = _
  rw [← List.map_map, inside_map]

theorem normalMap (w : u.Seed) :
    w.gens.map u.upperBase.action = Image.normal (u.factor.upper.map u.base.action)
      (u.upperBase.action w.g :: u.factor.lower.map u.base.action) := by
  let := u.upperBase.injective.decidableEq
  rw [Joint.Section.Seed.gens, Image.normal_map u.permutation u.faithful
    (List.finRange s) List.mem_finRange u.upperBase.action u.upperBase.injective
    (Fintype.card_fin _), upperMap, List.map_cons, lowerMap]

end View

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {H : α → Type}
    [∀ i, Group (H i)] (u : ∀ i, Joint.Section (d i) (s i) (H i))

theorem relations (hl : PermList Γ (fun i => (u i).factor.lower.map (u i).base.action)) :
    PermList Γ (fun i => (u i).relations.map (u i).upperBase.action) := by
  apply Word.congr hl
  intro i
  simp only [lowerMap]

theorem generators (w : ∀ i, (u i).Seed) (hn : Num Γ s)
    (hl : PermList Γ (fun i => (u i).factor.lower.map (u i).base.action))
    (hu : PermList Γ (fun i => (u i).factor.upper.map (u i).base.action))
    (hg : Scan.Table Γ (fun i => (u i).upperBase.action (w i).g)) :
    PermList Γ (fun i => (w i).gens.map (u i).upperBase.action) := by
  apply Word.congr (hu.normal (hl.cons hg) hn)
  intro i
  simp only [normalMap]

theorem givenRoot (z : α → Job) (h : Seeded Γ z) :
    PermList Γ (fun i => (z i).w.gens.map (z i).step.context.upperBase.action) := by
  apply Word.congr h.root
  intro i
  exact congrArg (Codec.permutation (z i).x.b).list.put
    (List.map_map (l := (z i).w.gens) (f := (z i).U.group.subtype) (g := (z i).x.P.subtype))

end GI.RAM.First.Affine.Chart.Seed
