module

public import GIMachine.Quartic.Affine.Height.Interface
public import GIMachine.First.Atom.Pointwise.Domain
public import GIMachine.First.Atom.Lift.Result

@[expose] public section

/-!
# Evaluating a simple projection and restricting the source list

The numbering of the target follows its own domain order. Recover the
target action on a requested list by paired lifting, then stabilize
all target points and compress the remaining source permutations.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Faithful GI.Height.Compute GI.Vector.Affine.Search

variable {α β : Type} {Γ : Context α} {Δ : Context β} {v : α → Atom.View}
    {s : ∀ a, List (v a).G} {y : ∀ a, MapAt (v a)}

namespace Known

theorem pull (h : Known Γ v s y) (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Known Δ (fun z => v (e z)) (fun z => s (e z)) (fun z => y (e z)) :=
  ⟨h.degree.pull e r hr, Word.pull h.images e r hr⟩

theorem liftFin (h : Known Γ v s y) (m : α → ℕ) :
    Known (Γ.bindFin m) (fun z => v z.1) (fun z => s z.1) (fun z => y z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

variable (h : Known Γ v s y) (hs : ∀ a, listGroup (s a) = ⊤)
    (hn : Num Γ (fun a => (v a).n)) (hsrc : Shown Γ v s)
    (t : ∀ a, List (v a).G) (ht : Shown Γ v t)

include h hs hn hsrc ht

theorem transfer : PermList Γ (fun a => (t a).map (action (y a))) :=
  Atom.Lift.transfer (fun a => (v a).act) (fun a => action (y a))
    (fun a => (v a).faithful) s t hs hn h.degree hsrc h.images ht

theorem restrict : Shown Γ v (fun a => (y a).restrict (v a).D (t a)) := by
  have hp := h.transfer hs hn hsrc t ht
  let σ := fun a => (y a).domain.ρ.comap (y a).p
  have hp' : PermList Γ (fun a => (t a).map
      ((target (y a)).e.permCongrHom.toMonoidHom.comp (σ a).toPerm)) := by
    apply Word.congr hp
    intro a
    have he : (σ a).toPerm = (y a).domain.ρ.toPerm.comp (y a).p := by
      ext g x
      simp [σ]
    dsimp only
    rw [he]
    rfl
  have hr := Atom.Pointwise.kernelList v t σ (fun a => (target (y a)).e)
    (fun a => (y a).domain.points) (fun a => (target (y a)).order) hn ht h.degree hp'
  exact Atom.Pointwise.reduced v _ hn hr

end Known

end GI.RAM.First.Quartic.Inflation.Affine.Height
