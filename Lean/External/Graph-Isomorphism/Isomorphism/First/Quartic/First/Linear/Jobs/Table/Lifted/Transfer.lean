module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Send

@[expose] public section

/-!
# Execution using the ambient channel

Only requests actually reached by the two nested substitutions need
to be answered. In particular this statement allows the ambient
converter to guard its response by a request-size test.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Tables.Fixed GI.Tables.Fixed.Quartic

open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame

open GI.RAM.First.Image

namespace Link

variable {α : Type} {Γ : Context α} {x : α → Link}

def Ports (Γ : Context α) (x : α → Link) : Prop :=
  ∀ {β : Type} {Δ : Context β} (e : β → α) (addr : Γ.Key → Δ.Key),
    (∀ j b, Δ.val (addr j) b = Γ.val j (e b)) →
    ∀ w : ∀ i, (x (e i)).Ask, (∀ i, (x (e i)).reached (w i)) →
      Word Δ (fun i => (x (e i)).question (w i)) →
      Plays Δ (fun i => (x (e i)).script (w i)) (fun i => (x (e i)).response (w i))

theorem ports (gens : PermList Γ (fun i => (x i).T.gens.map (x i).T.action))
    (sound : ∀ i, (x i).sound) (outside : Ports Γ x) :
    Lifted.Ports Γ (fun i => (x i).inner) := by
  intro β Δ e addr he w active word
  let j := fun i => x (e i)
  let q := fun i => (j i).lifted (w i) (active i)
  have hw : Word Δ (fun i => (j i).question (q i)) :=
    Rebase.question (fun i => (j i).R) (fun i => (j i).T) (fun i => (j i).i)
      (fun i => (w i).val) (fun i => (j i).same) (Word.pull gens e addr he) word
  have play := outside e addr he q (fun i => (j i).active (w i) (active i)) hw
  exact play.congr (fun i => ((j i).outgoing (w i) (active i)).symm)
    (fun i => ((j i).incoming (w i) (active i) (sound (e i))).symm)

theorem run {work : ℕ → ℕ} (compute : ComputesAt work) (degree : Num Γ (fun i => (x i).d))
    (scale : Num Γ (fun i => work (x i).d))
    (input : Word Γ (fun i => ((x i).t.packet (x i).R).encode))
    (gens : PermList Γ (fun i => (x i).T.gens.map (x i).T.action))
    (sound : ∀ i, (x i).sound) (outside : Ports Γ x) :
    Plays Γ (fun i => (x i).log) (fun i => (x i).answer) :=
  (Lifted.run (x := fun i => (x i).inner) compute degree scale input
    (fun i => (x i).valid (sound i)) (ports gens sound outside)).congr
      (fun i => (x i).log_eq.symm) (fun i => (x i).answer_eq.symm)

end Link

end GI.Quartic.TableRAM.Lifted
