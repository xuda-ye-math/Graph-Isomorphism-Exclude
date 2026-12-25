module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Capacity
public import GIReduce.Auxiliary.SingleExponential.Refinement.Iteration

@[expose] public section

/-!
# Bounding and running the loop of side restrictions

The initial column counts determine the exact number of ticks.
One final evaluation on the stationary state will handle the exit.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.RefinementRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Refinement BasisRAM

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {O W : α → Type} [∀ i, Ring (O i)] [∀ i, Algebra (ZMod (p i)) (O i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]

theorem evaluate {S D : α → Type*} {m : ∀ i, S i → ℕ} (v : ∀ i, Driver (m i) (D i))
    (code : ∀ i, S i → Bits) (s : ∀ i, S i) {bound : α → ℕ}
    (initial : Word Γ (fun i => code i (s i)))
    (rank : Num Γ (fun i => m i (s i))) (hb : Num Γ bound)
    (small : ∀ i r, (code i r).length ≤ bound i)
    (step : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ r : ∀ i, S (e i), Word Δ (fun i => code (e i) (r i)) →
      Word Δ (fun i => code (e i) ((v (e i)).tick (r i)))) :
    Word Γ (fun i => code i ((v i).last (s i))) := by
  let r := fun i k => (v i).tick^[k] (s i)
  let y := fun i k => code i (r i k)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun t => y t.1 t.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have cur : Word Δ (fun t => y t.1 t.2) := Word.input Δ none
  apply Word.iterate (v := y) initial rank _ hb (fun _ _ _ => small _ _)
  apply (step inc (fun t => r t.1 t.2) cur).congr
  intro t
  unfold y r
  rw [Function.iterate_succ_apply']

variable {G : α → Type} [∀ i, Group (G i)] [∀ i, Finite (O i)]
    {T : ∀ i, Set (G i)} {Z : ∀ i, Set (W i)ˣ}
    {B : ∀ i, Ground (ZMod (p i)) (O i) (W i)} {l : ∀ i, List (G i)}
    {s : ∀ i, GI.Auxiliary.SingleExponential.Refinement.State (B i) (T i) (Z i)}

variable {D : α → Type*}
    (v : ∀ i, Driver (GI.Auxiliary.SingleExponential.Refinement.State.weight (B := B i) (T := T i) (Z := Z i)) (D i))

theorem iterate (base : Static Γ B) (initial : Current Γ l s)
    (next : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ q : ∀ i, GI.Auxiliary.SingleExponential.Refinement.State (B (e i)) (T (e i)) (Z (e i)),
      Current Δ (fun i => l (e i)) q →
        Word Δ (fun i => packet (l (e i)) ((v (e i)).tick (q i)))) :
    Current Γ l (fun i => (v i).last (s i)) := by
  have u := evaluate v (fun i => packet (l i)) s initial.pack initial.weight
    (initial.limit_num base) (fun i x => packet_length _ x)
    (fun inc q word => next inc q ((base.weaken inc).unpack (s := q) word))
  exact base.unpack (s := fun i => (v i).last (s i)) u

end GI.RAM.Auxiliary.SingleExponential.RefinementRAM
