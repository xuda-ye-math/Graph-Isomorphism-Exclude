module

public import Isomorphism.LogSquared.CoordinateRAM.PointOrderHit

@[expose] public section

/-! # Iterate the choice of images with one saved permutation table -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

namespace Presentation
open Atom GI.Service.Domain.Ordered
variable (v : α → View) (s : ∀ a, List (v a).G) (x : ∀ a, (v a).X)
    (u : ∀ a, (v a).G)

theorem stabilize (i : α → ℕ) (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act)) (hi : Num Γ i) :
    PermList Γ (fun a => (level (v a).D (s a) (i a)).map (v a).act) := by
  let l := fun a => (v a).D.points
  have h := Pointwise.all_points v hn
  exact Pointwise.fastPointwise v s (fun a => (l a).take (i a)) l hn hs
    (Pointwise.take_word v l i h hi) h

theorem minimum (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hu : Scan.Table Γ (fun a => (v a).act (u a))) :
    Scan.Table Γ (fun a => (v a).act (least (v a).D (s a) (u a))) := by
  let l := fun a => (v a).D.points
  let k := fun a => (l a).length
  let t := fun a => walk (v a).D (s a) (u a)
  let w := fun a i => (Codec.permutation (v a).n).put ((v a).act (t a i))
  let Δ := (Γ.bindFin k).adjoin (fun z => w z.1 z.2.val)
  let b := fun z : Σ a, Fin (k a) => v z.1
  have hi : Num Δ (fun z => z.2.val) := (Num.finIndex Γ k).pull id some (fun _ _ => rfl)
  have n : Num Δ (fun z => (b z).n) := (hn.liftFin k).pull id some (fun _ _ => rfl)
  have seeds : PermList Δ (fun z => (s z.1).map (b z).act) :=
    Word.pull (hs.liftFin k) id some (fun _ _ => rfl)
  have old : Scan.Table Δ (fun z => (b z).act (t z.1 z.2.val)) := Word.input Δ none
  have fix := stabilize b (fun z => s z.1) (fun z => z.2.val) n seeds hi
  have x := Pointwise.get_num b (fun z => l z.1) Sigma.snd (Pointwise.all_points b n) hi
  have run := next b _ (fun z => (l z.1).get z.2) _ n fix x old
  have iter : Word Δ (fun z => w z.1 (z.2.val+1)) := by
    apply Word.congr run
    intro z
    dsimp only [w,t,b,l,List.get_eq_getElem]
    rw [walk,dite_eq_left (show z.2.val < (v z.1).D.points.length from z.2.isLt)]
  have d := hn.add (Num.const _ 1)
  have cap := (d.mul d).congr (fun a => (pow_two ((v a).n+1)).symm)
  exact Word.iterateFin (v := w) hu (Probe.points_length v hn) iter cap
    (fun _ _ _ => permutation_size _)

end Presentation

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
