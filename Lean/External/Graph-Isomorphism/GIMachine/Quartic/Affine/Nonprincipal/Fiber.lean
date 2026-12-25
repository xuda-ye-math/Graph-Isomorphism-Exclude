module

public import GIMachine.Quartic.Affine.Nonprincipal.View
public import GIMachine.Quartic.Solvable.Evaluate.AffineInterface
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Additive.Fiber

@[expose] public section

/-!
# Additive preimages on any listed translation subgroup

The ordered subgroup list is read in the ambient permutation domain.
Evaluate the cocycle on this list, keeping repetitions and order. A
restriction of the same point numbering supplies the additive sift.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra.Transport

theorem member_list {G Y : Type} [Group G] (J : Subgroup G)
    (s : List G) (hs : listGroup s = J) (g : G → Y) :
    (asMembers J s hs).map (fun a => g a.val) = s.map g := by
  rw [asMembers,List.map_map]
  exact List.attach_map_val (l := s) (f := g)

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (ev : Evaluates) (J : ∀ a, Subgroup (M a).G)
    (s : ∀ a, List (M a).G) (hs : ∀ a, listGroup (s a) = J a)
    (hg : PermList Γ (fun a => (s a).map (u a)))

include h v ev hg

omit [∀ a, DecidableEq (P a)] in
theorem offsets :
    Word Γ (fun a => rows (M a).coords ((s a).map (x a).f)) := by
  let k := fun a => (s a).length
  have he := ev (M := fun z : Σ a, Fin (k a) => M z.1) (h.liftFin k)
    (fun z => (v z.1).faithful) (fun z => (s z.1).get z.2)
    (Atom.Probe.entries (l := s) (f := fun a => u a) hg h.degree)
  have ht := collect Codec.nat.list s (fun a g => values (M a).coords ((x a).f g))
    (Atom.Probe.count (l := s) (f := fun a => u a) hg) he.2
  apply ht.congr
  intro a
  simp only [rows,List.map_map]
  rfl

theorem fiber (y : ∀ a, (M a).V)
    (hy : Word Γ (fun a => row (M a).coords (y a))) :
    Word Γ (fun a => Solvable.reply ((u a).comp (J a).subtype)
      ((x a).translations (J a) (s a) (hs a) (y a))) := by
  let w := fun a => (view (v a)).restrict (J a)
  let t := fun a => asMembers (J a) (s a) (hs a)
  let f := fun a (g : J a) => (x a).f g.val
  have hw (a : α) : (w a).act = (u a).comp (J a).subtype := by
    exact congrArg (fun b : (M a).G →* Perm (m a) => b.comp (J a).subtype) (view_act (v a))
  have ht : PermList Γ (fun a => (t a).map (w a).act) := by
    apply Word.congr hg
    intro a
    dsimp only [t]
    rw [hw,← member_list (J a) (s a) (hs a) (u a)]
    rfl
  have hf : Word Γ (fun a => rows (M a).coords ((t a).map (f a))) := by
    apply (offsets h v ev s hg).congr
    intro a
    dsimp only [f,t]
    rw [member_list]
  apply (Solvable.Additive.fiber (fun a => (M a).coords) w t f h.prime h.degree ht hf
    y hy).congr
  intro a
  exact congrArg (fun b : J a →* Perm (m a) => Solvable.reply b
    ((x a).translations (J a) (s a) (hs a) (y a))) (hw a)

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
