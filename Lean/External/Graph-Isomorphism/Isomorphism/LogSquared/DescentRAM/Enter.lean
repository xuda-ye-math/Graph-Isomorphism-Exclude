module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.LogSquared.DescentRAM.Resume

@[expose] public section

/-!
# The entry instruction

The effective selector is run on the affine packet. Only its negative
branch uses a simple solver. Its positive branch emits the new quotient
packet and saves the original packet together with the selected rows.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3300
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideTraversal
open GI.LogSquared.Wide

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Bound

variable {α β : Type} {Γ : Formula.Context α}

open GI.Faithful GI.RAM.First.Quartic.Inflation

variable {a : α → Root}

open Tape Labels

variable {l : α → Script} {v u : α → Bits}

/-- Execute the actual simple stages in any larger register context. -/
def Screens (Γ : Formula.Context α) (a : α → Root) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (b : ∀ i, Node (a (e i))) (hs : ∀ i, (b i).M.action.Simple),
      Word Δ (fun i => (b i).input) →
      Plays Δ (fun i => (a (e i)).log ((b i).screen (hs i)).body)
        (fun i => Solvable.reply (b i).act
          (((b i).screen (hs i)).body.run (a (e i)).respond))

theorem Screens.reindex (s : Screens Γ a) (f : β → α) :
    Screens (Γ.reindex f) (fun i => a (f i)) := by
  intro γ Δ e inc
  exact s (e := f ∘ e) ⟨inc.port,inc.value⟩

theorem enter_current (s : Screens Γ a)
    (ok : ∀ i, (a i).ports.enter (u i) (l i) (v i)) (word : Word Γ u) : Plays Γ l v := by
  choose b eq starts using ok
  have packet := word.congr eq
  have select := Node.selection (b := b) packet
  apply Plays.ifTest (leading select)
  · intro β f tag
    have part (i : β) : ∃ C, (b (f i)).M.select (b (f i)).positive = .inl C ∧
        l (f i) = [] ∧ v (f i) =
          call (Fork.mk (b (f i)) C).upper.input ++ call (Fork.mk (b (f i)) C).keep := by
      rcases starts (f i) with ⟨hs,sel,_⟩ | yes
      · have bad := tag i
        unfold Node.tag at bad
        rw [sel] at bad
        exact (Bool.false_ne_true bad).elim
      exact yes
    choose C sel empty out using part
    let t := fun i => Fork.mk (b (f i)) (C i)
    have rows : Word (Γ.reindex f) (fun i => (t i).rows) := by
      apply ((select.reindex f).drop (Num.const _ 1)).congr
      intro i
      dsimp only [Function.comp_apply,Node.tag]
      rw [sel]
      rfl
    exact (Plays.done (Fork.opened (t := t) (packet.reindex f) rows)).congr
      (fun i => (empty i).symm) (fun i => (out i).symm)
  · intro β f tag
    have part (i : β) : ∃ hs, (b (f i)).M.select (b (f i)).positive = .inr hs ∧
        l (f i) = (b (f i)).log ∧ v (f i) = back (b (f i)).output := by
      rcases starts (f i) with yes | ⟨C,sel,_⟩
      · exact yes
      exact (tag i (by unfold Node.tag; rw [sel]; rfl)).elim
    choose hs sel log out using part
    have run := s (e := f) (Δ := Γ.reindex f) ⟨id,fun _ _ => rfl⟩
      (fun i => b (f i)) (fun i => (hs i).down) (packet.reindex f)
    have solved := fun i => (b (f i)).simple (sel i)
    have stage : Plays (Γ.reindex f) (fun i => l (f i)) (fun i => (b (f i)).output) :=
      run.congr (fun i => ((log i).trans (solved i).1).symm) (fun i => (solved i).2.symm)
    apply stage.finish
    intro γ e answer
    exact (write true answer).congr fun i => (out (e i)).symm

theorem enter (s : Screens Γ a) : Tape.Executes Γ (fun i => (a i).ports.enter) := by
  intro β Δ e inc u l v
  have child : Screens Δ (fun i => a (e i)) := by
    intro γ Λ f k
    exact s (e := e ∘ f)
      ⟨k.port ∘ inc.port,fun j i => (k.value (inc.port j) i).trans (inc.value j (f i))⟩
  exact enter_current child

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideTraversal
end
