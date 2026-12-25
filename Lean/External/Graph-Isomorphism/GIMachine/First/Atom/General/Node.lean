module

public import GIMachine.First.Atom.Result
public import GIMachine.First.Atom.GeneralFinder
public import GIMachine.First.Atom.General.Selector

@[expose] public section

/-!
# Selecting the faithful atom and lifting it to any strict section

After exposure the designated answer is the faithful atom on the
ordered exposed domain. A selector with constant parameter zero
computes that element. Both lists at a strict section are already in
the same ambient coordinates as the action of the upper node.
-/

noncomputable section

namespace GI.RAM.First.Atom.General

open Formula GI.ChiefStep GI.Service GI.Tables.Fixed

def faithfulSelector : Selector where
  accept v _ s hs _ y := (v.D.faithfulAtom s hs).val = y
  compute v _ s hs _ y hy hn hg _ := by
    apply Word.congr (Atom.faithful v s hs hn hg)
    intro a
    exact congrArg (fun g => (Codec.permutation (v a).n).put ((v a).act g)) (hy a)

theorem atom (solve : Selecting) {α : Type} {Γ : Context α}
    (v : α → View) (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    {T : α → Type} [∀ a, Group (T a)] [∀ a, Nontrivial (T a)]
    (φ : ∀ a, (v a).G →* T a) (hφ : ∀ a, Function.Surjective (φ a))
    (t : ∀ a, List (v a).G) (ht : ∀ a, listGroup (t a) = (φ a).ker)
    (hn : Num Γ (fun a => (v a).n))
    (hg : Image.PermList Γ (fun a => (s a).map (v a).act))
    (hu : Image.PermList Γ (fun a => (t a).map (v a).act)) :
    Scan.Table Γ (fun a => (v a).act
      ((v a).D.atom (s a) (hs a) (φ a) (hφ a) (t a) (ht a)).val) := by
  let E := fun a => (v a).D.expose (s a) (hs a) (φ a) (hφ a) (t a) (ht a)
  exact solve faithfulSelector v s hs φ hφ t ht (fun _ => 0)
    (fun a => ((E a).domain.faithfulAtom (E a).gens (E a).generated).val)
    (fun _ => rfl) hn hg hu (Num.const _ 0)

section Nodes

variable {d k : ℕ} {x : ImageTask d k} (B U : Node x)

def upper : View where
  G := U.group
  X := Fin x.b
  D := U.faithfulDomain
  n := x.b
  e := Equiv.refl _
  order := by simp [Node.faithfulDomain]

theorem visible : (upper U).act = x.P.subtype.comp U.group.subtype := by
  change (Equiv.refl (Fin x.b)).permCongrHom.toMonoidHom.comp
    (RightAction.ofPerm (x.P.subtype.comp U.group.subtype)).toPerm = _
  rw [RightAction.toPerm_ofPerm]
  rfl

theorem lifted (h : B.group ≤ U.group) :
    (B.lower U h).map (upper U).act = B.gens.map x.P.subtype := by
  rw [visible,Node.lower]
  exact (List.map_map (l := liftList U.group B.gens (B.generated.le.trans h))
    (g := x.P.subtype) (f := U.group.subtype)).symm.trans
    (congrArg (List.map x.P.subtype) (liftList_map _ _ _))

theorem generators :
    (fullList U.group U.gens U.generated).map (upper U).act = U.gens.map x.P.subtype :=
  lifted U U le_rfl

end Nodes

set_option maxHeartbeats 600000 in
theorem finder (solve : Selecting) : GeneralFinder where
  find := by
    intro α Γ d k x B U h hn hb hu
    let v := fun a => upper (U a)
    let s := fun a => fullList (U a).group (U a).gens (U a).generated
    let t := fun a => (B a).lower (U a) (h a).le
    let T := fun a => sectionGroup (B a).group (U a).group
    let : ∀ a, Nontrivial (T a) := fun a => (B a).nontrivial_section (U a) (h a)
    let φ := fun a => (QuotientGroup.mk' (B a).group).subgroupMap (U a).group
    have hg : Image.PermList Γ (fun a => (s a).map (v a).act) := by
      apply Word.congr hu
      intro a
      exact congrArg (Codec.permutation (x a).b).list.put (generators (U a)).symm
    have ht : Image.PermList Γ (fun a => (t a).map (v a).act) := by
      apply Word.congr hb
      intro a
      exact congrArg (Codec.permutation (x a).b).list.put (lifted (B a) (U a) (h a).le).symm
    apply Word.congr (atom solve v s (fun _ => fullList_eq _ _ _) (T := fun a => ↥(T a)) φ
      (fun _ => MonoidHom.subgroupMap_surjective _ _) t
      (fun a => (B a).lower_eq (U a) (h a).le) hn hg ht)
    intro a
    dsimp only [v]
    rw [visible]
    rfl

end GI.RAM.First.Atom.General
