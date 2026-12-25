module

public import GIMachine.Quartic.Affine.Principal.Below
public import GIMachine.Quartic.Affine.Principal.Cursor
public import GIMachine.Quartic.Affine.Nonprincipal.Section
public import GIMachine.Quartic.Affine.Nonprincipal.View

@[expose] public section

/-!
# One controlled step below a normal endpoint

Use the restricted atom selector and then perform all normal closures
and derived subgroups on the full domain. Both the final endpoint and
the seed are retained for the layer classification.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine

open Nonprincipal

section One

variable (v : Atom.View) (s : List v.G) (hs : listGroup s = ⊤)
    (B K : Endpoint v) (h : B.group < K.group)

theorem inside_eq :
    (B.insideStep v.D K s hs h).val.upper =
        climb v s hs B (B.belowAtom v.D K h).val.val ∧
      (B.insideStep v.D K s hs h).val.seed = (B.belowAtom v.D K h).val.val := by
  rw [Search.Node.insideStep]
  dsimp only
  split
  · next ht =>
    exact ⟨by simp only [climb,ite_eq_left ht],rfl⟩
  · next ht =>
    refine ⟨?_,rfl⟩
    simp only [climb,ite_eq_right ht]
    exact descend_eq v s hs B _ _ _ _ _

end One

section Formula

variable {α : Type} {Γ : Context α} (v : α → Atom.View)
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (B K : ∀ a, Endpoint (v a)) (h : ∀ a, (B a).group < (K a).group)

theorem inside_word (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (s a).map (v a).act))
    (hb : Given Γ v B) (hk : Given Γ v K) :
    Given Γ v (fun a => ((B a).insideStep (v a).D (K a) (s a) (hs a) (h a)).val.upper) ∧
    Scan.Table Γ (fun a => (v a).act
      ((B a).insideStep (v a).D (K a) (s a) (hs a) (h a)).val.seed) := by
  have ha := belowAtom v B K h hn hb hk
  have hu := climb_word v s hs B _ hn hg hb ha
  constructor
  · apply Word.congr hu
    intro a
    dsimp only
    rw [(inside_eq (v a) (s a) (hs a) (B a) (K a) (h a)).1]
  · apply Word.congr ha
    intro a
    dsimp only
    rw [(inside_eq (v a) (s a) (hs a) (B a) (K a) (h a)).2]

end Formula

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (v : ∀ a, Descent.View (M a) (u a)) (h : Data Γ u x)
    (B K : ∀ a, (M a).NormalNode) (hl : ∀ a, (B a).group < (K a).group)

include h v in
theorem inside
    (hb : PermList Γ (fun a => (B a).gens.map (u a)))
    (hk : PermList Γ (fun a => (K a).gens.map (u a))) :
    PermList Γ (fun a => ((B a).insideStep (M a).domain (K a)
      (M a).gens (M a).generated (hl a)).val.upper.gens.map (u a)) ∧
    Scan.Table Γ (fun a => u a
      ((B a).insideStep (M a).domain (K a) (M a).gens (M a).generated (hl a)).val.seed) := by
  let w := fun a => searchView (v a)
  have convert (L : ∀ a, List (M a).G) (hg : PermList Γ (fun a => (L a).map (u a))) :
      PermList Γ (fun a => (L a).map (w a).act) := by
    apply Word.congr hg
    intro a
    dsimp only [w]
    rw [search_act]
  obtain ⟨hy,ht⟩ := inside_word w (fun a => (M a).gens) (fun a => (M a).generated)
    B K hl h.degree (convert _ h.perms) (convert _ hb) (convert _ hk)
  constructor
  · apply Word.congr hy
    intro a
    dsimp only [w]
    rw [search_act]
  · apply Word.congr ht
    intro a
    dsimp only [w]
    rw [search_act]

end GI.RAM.First.Quartic.Inflation.Affine.Principal
