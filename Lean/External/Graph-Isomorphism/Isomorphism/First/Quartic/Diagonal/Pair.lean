module

public import Isomorphism.First.Quartic.Diagonal.Lift

@[expose] public section

/-!
# Computing the two views of the correlated pair

The first view numbers the full source square for the return map. In
the second view each column keeps only the local action. Both views
use the same lifts, kernel entries and representative.
-/

namespace GI.RAM.ShortRead.Diagonal

open Formula First GI.Faithful First.Image

variable {α : Type} {Γ : Context α} {d : α → ℕ}
    {r : ∀ a, Short (d a)} {z : ∀ a, GeneratorCoset (r a).Top}

theorem source (h : Shape Γ r) (s : ∀ a, GeneratorCoset (r a).Source)
    (hs : Word Γ (fun a => Pullback.coset (r a).onSource (s a)))
    (hz : Visible Γ (fun a => (r a).onTop) z) :
    Lifted Γ (fun a => (r a).onSource) (s := s) (f := fun a => (r a).first)
      (fun a => Lifts.compute (r a).onSource (r a).onTop (r a).onSource_injective
        (r a).onTop_injective (r a).first (s a).generators) z := by
  have x := visible (fun a => (r a).onSource) s h.degree hs
  have y : Visible Γ (fun a => (r a).onTop.comp (r a).first) s :=
    ⟨h.first_list (fun a => (s a).generators) (fun _ => id) x.gens,
      h.first_column (g := fun a => (s a).rep) x.rep⟩
  exact lift (fun a => (r a).onSource) (fun a => (r a).onTop)
    (fun a => (r a).onSource_injective) (fun a => (r a).onTop_injective)
    (fun a => (r a).first) s z h.degree h.topDegree x y hz

theorem project (h : Shape Γ r) (s : ∀ a, GeneratorCoset (r a).Source)
    (v : ∀ a, Lifts (r a).first (listGroup (s a).generators))
    (hs : Lifted Γ (fun a => (r a).onSource) (s := s) (f := fun a => (r a).first) v z) :
    Lifted Γ (fun a => (r a).onLocal.comp (r a).second)
      (s := s) (f := fun a => (r a).first) v z :=
  ⟨h.second_list (fun a => (z a).generators) (fun a => (v a).pick) hs.picks,
    h.second_list (fun a => (v a).kernel) (fun _ => id) hs.kernel,
    h.second_column (g := fun a => (v a).representative (s a).rep (z a).rep) hs.rep⟩

theorem paired (hr : Word Γ (fun a => (r a).encode))
    (hz : Word Γ (fun a => (r a).topWire (z a))) :
    Word Γ (fun a => Pullback.coset (Wreath.square (r a).onSource)
      ((r a).paired (r a).computed (z a))) ∧
    Word Γ (fun a => Pullback.coset ((r a).square.action.comp
      ((r a).second.prodMap (r a).second)) ((r a).paired (r a).computed (z a))) := by
  obtain ⟨t,l⟩ := parseShort (r := r) hr
  have h := shape (r := r) t l
  have p := visible (fun a => (r a).onTop) z h.topDegree hz
  let x := fun a => (r a).left
  let y := fun a => (r a).right
  let v := fun a => (r a).computed.left
  let w := fun a => (r a).computed.right
  have hx := source (z := z) h x (h.coset x t.left l.left) p
  have hy := source (z := z) h y (h.coset y t.right l.right) p
  exact ⟨combine (fun a => (r a).onSource) (fun a => (r a).first) x y v w z h.degree hx hy,
    combine (fun a => (r a).onLocal.comp (r a).second) (fun a => (r a).first)
      x y v w z h.localDegree (project (z := z) h x v hx) (project (z := z) h y w hy)⟩

end GI.RAM.ShortRead.Diagonal
