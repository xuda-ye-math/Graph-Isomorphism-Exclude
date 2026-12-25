module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Stationary
public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Action

@[expose] public section

/-!
# Both moving blocks in output slot order

The algebra comes from the preimage of the output slot. Only its
second copy is conjugated. This avoids a reordering of equations
even when the same source algebra is read several times.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Independent

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    {w : ∀ i, Route (z i).C.activePerm}

namespace Shown

variable (h : Shown Γ z) (route : RouteData Γ z w)

include h route

theorem activePair (a : ∀ i, (z i).C.activeSlots)
    (ha : Spectral.At Γ (fun i => (z i).C.activeRows) a) :
    Word Γ (fun i => Elimination.rows (z i).M.coords.endomorphisms.tests
      ((z i).C.activeAlgebra ((w i).source (a i)))) ∧
    Word Γ (fun i => Elimination.rows (z i).M.coords.endomorphisms.tests
      (((z i).C.activeAlgebra ((w i).source (a i))).map
        ((z i).M.action.onEnd.act ((w i).letter (a i))))) := by
  obtain ⟨src,move⟩ := route.read a ha
  have left := h.layers.activeAlgebra (fun i => (w i).source (a i)) src
  exact ⟨left,h.data.conjugateRows (fun i => (z i).view.faithful)
    (fun i => (w i).letter (a i)) move _ left⟩

theorem movingRows :
    Word Γ (fun i => Elimination.rows (z i).M.coords.endomorphisms.tests
      ((z i).sourceRows (w i))) ∧
    Word Γ (fun i => Elimination.rows (z i).M.coords.endomorphisms.tests
      ((z i).imageRows (w i))) := by
  let l := fun i => (z i).C.activeRows
  let n := fun i => (l i).length
  let a := fun j : Σ i, Fin (n i) => (l j.1).get j.2
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let e : (Σ i, Fin (n i)) → α := Sigma.fst
  have k := h.pull (Δ := Γ.bindFin n) e inc.port inc.value
  have sub : RouteData (Γ.bindFin n) (fun j => z j.1) (fun j => w j.1) :=
    RouteData.weaken route (e := e) inc
  have pair := Shown.activePair (Γ := Γ.bindFin n) (z := fun j => z (e j)) (w := fun j => w (e j)) k sub a
    ⟨Sigma.snd,Num.finIndex Γ n,fun _ => rfl⟩
  have hn := h.layers.activeLength
  exact ⟨collectRows (cs := fun i => (z i).M.coords.endomorphisms.tests) l
    (fun i x => (z i).C.activeAlgebra ((w i).source x)) hn pair.1,
    collectRows (cs := fun i => (z i).M.coords.endomorphisms.tests) l
      (fun i x => ((z i).C.activeAlgebra ((w i).source x)).map
        ((z i).M.action.onEnd.act ((w i).letter x))) hn pair.2⟩

end Shown

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
