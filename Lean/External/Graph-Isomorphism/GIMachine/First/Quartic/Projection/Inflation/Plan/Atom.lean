module

public import GIMachine.First.Quartic.Projection.Inflation.Plan.Slice
public import GIMachine.First.Atom.General.Result

@[expose] public section

/-!
# The exact atom selected in a strict interval

Use the restricted faithful domain and the original order of the
lifted generators. The quotient homomorphism has the given lower
group as kernel. Its codomain is nontrivial by strict inclusion.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Plan

open Formula Image GI.Faithful GI.Faithful.Layer GI.Service

section Lifts

variable {d : ℕ} {J : TopBase d} (B U : Slice J)

def upper := (view J).restrict U.group

theorem upper_act : (upper U).act = J.cover.group.subtype.comp U.group.subtype := by
  exact (Atom.View.restrict_act (view J) U.group).trans
    (congrArg (fun f => f.comp U.group.subtype) (view_act J))

theorem lifted (h : B.group ≤ U.group) :
    (liftList U.group B.gens (B.generated.le.trans h)).map (upper U).act =
      B.gens.map J.cover.group.subtype := by
  rw [upper_act]
  exact (List.map_map (l := liftList U.group B.gens (B.generated.le.trans h))
    (g := J.cover.group.subtype) (f := U.group.subtype)).symm.trans
      (congrArg (List.map J.cover.group.subtype) (liftList_map _ _ _))

theorem generators :
    (fullList U.group U.gens U.generated).map (upper U).act =
      U.gens.map J.cover.group.subtype :=
  lifted U U le_rfl

end Lifts

variable {α : Type} {Γ : Context α} {d : α → ℕ} {J : ∀ a, TopBase (d a)}
    {B U : ∀ a, Slice (J a)}

set_option maxHeartbeats 600000 in
theorem pick (hn : Num Γ (fun a => (J a).degree))
    (hb : Given Γ B) (hu : Given Γ U) (lt : ∀ a, (B a).group < (U a).group) :
    Scan.Table Γ (fun a => (J a).cover.group.subtype
      ((B a).pick (U a) (lt a)).val.val) := by
  let v := fun a => upper (U a)
  let s := fun a => fullList (U a).group (U a).gens (U a).generated
  let t := fun a => liftList (U a).group (B a).gens ((B a).generated.le.trans (lt a).le)
  let T := fun a => (B a).factor (U a)
  let : ∀ a, Nontrivial (T a) := fun a => (B a).nontrivial (U a) (lt a)
  let φ := fun a => (B a).image (U a)
  have hg : PermList Γ (fun a => (s a).map (v a).act) := by
    apply Word.congr hu
    intro a
    exact congrArg (Codec.permutation _).list.put (generators (U a)).symm
  have ht : PermList Γ (fun a => (t a).map (v a).act) := by
    apply Word.congr hb
    intro a
    exact congrArg (Codec.permutation _).list.put (lifted (B a) (U a) (lt a).le).symm
  apply Word.congr (Atom.General.atom Atom.General.select v s (fun _ => fullList_eq _ _ _)
    (T := fun a => ↥(T a)) φ (fun _ => MonoidHom.subgroupMap_surjective _ _) t
    (fun a => (B a).lower_eq (U a) (lt a).le) hn hg ht)
  intro a
  dsimp only [v]
  rw [upper_act]
  rfl

end GI.RAM.First.Quartic.Inflation.Plan
