module

public import GIMachine.First.Quartic.Projection.Listed.Spread.Goals
public import GIMachine.First.Quartic.Projection.Listed.Spread.Matches
public import GIMachine.First.Cap.Log
public import Isomorphism.First.Alternative.Short.Pullback.Coset

@[expose] public section

/-!
# Splitting a listed equalizer by its active slots

The subset mask and the numbered coset are the only branch-specific
inputs. The orbit routine may use the entire set of subsets as a
bound. A unary upper bound on that number suffices to run the formula.
-/

namespace GI.RAM.QuarticProjection.Listed.Spread

open Formula First ShortRead GI.Position

variable {α : Type} {Γ : Context α}

theorem word (M : α → Model) (I : ∀ a, (M a).SetOfSlots) (p : ∀ a, (M a).Pair)
    (hout : Visible Γ M) (hn : Num Γ (fun a => (M a).n))
    (hq : Num Γ (fun a => (M a).q)) (hc : Num Γ (fun a => 2 ^ (M a).q))
    (hI : Word Γ (fun a => mask (I a))) (hp : Word Γ (fun a => (M a).coset (p a))) :
    Word Γ (fun a => (M a).goals ((M a).spread (I a) (p a))) := by
  let ρ := fun a => Equalizer.positions (M a).w
  let u := fun a => (M a).action
  have card : Num Γ (fun a => Fintype.card (Finset (Fin (M a).q))) := by
    apply hc.congr
    intro a
    rw [Fintype.card_finset,Fintype.card_fin]
  obtain ⟨gens,rep⟩ := Pullback.parts u p (hn.add hn) hp
  obtain ⟨orbit,schreier⟩ := Cyclic.transversal (ρ := ρ) (x := I) (u := u)
    (fun a => (p a).generators) (hn.add hn) card (compare M I hout hn hq hI) gens
  have moved := Cyclic.spread_reps (ρ := ρ) (x := I) (u := u) p (hn.add hn) orbit rep
  refine goals M (fun a => (M a).spread (I a) (p a))
    (fun a => Sift.stabilizerList (ρ a) (I a) (p a).generators) ?_ hn moved schreier
  intro a z hz
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
  rfl

theorem bounded (M : α → Model) (I : ∀ a, (M a).SetOfSlots) (p : ∀ a, (M a).Pair)
    (hout : Visible Γ M) (hn : Num Γ (fun a => (M a).n))
    (hq : Num Γ (fun a => (M a).q)) {B : α → ℕ} (hc : Num Γ B)
    (bound : ∀ a, 2 ^ (M a).q ≤ B a)
    (hI : Word Γ (fun a => mask (I a))) (hp : Word Γ (fun a => (M a).coset (p a))) :
    Word Γ (fun a => (M a).goals ((M a).spread (I a) (p a))) :=
  word M I p hout hn hq ((Cap.capped hc hq).congr fun a => min_eq_right (bound a)) hI hp

/-- Transport visibility through an arbitrary enlargement of the input context. -/
theorem Visible.weaken {M : α → Model} (h : Visible Γ M) {β : Type}
    {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Visible Δ (fun b => M (e b)) := by
  intro γ Θ f nxt
  exact h (e := e ∘ f) ⟨nxt.port ∘ inc.port, fun i c =>
    (nxt.value (inc.port i) c).trans (inc.value i (f c))⟩

/-- The ordinary numbered representation needs no separate slot action
or arity input. The mask length gives the number of slots. -/
theorem numbered {d : α → ℕ} (t : ∀ a, Faithful.TopQuestion (d a))
    (I : ∀ a, (model (t a)).SetOfSlots) (p : ∀ a, (model (t a)).Pair)
    (hn : Num Γ (fun a => (t a).points)) {B : α → ℕ} (hc : Num Γ B)
    (bound : ∀ a, 2 ^ (t a).q ≤ B a)
    (hI : Word Γ (fun a => mask (I a)))
    (hp : Word Γ (fun a => (model (t a)).coset (p a))) :
    Word Γ (fun a => (model (t a)).goals ((model (t a)).spread (I a) (p a))) := by
  let M := fun a => model (t a)
  have hq : Num Γ (fun a => (M a).q) := hI.length.congr fun _ => List.length_ofFn
  exact bounded M I p (visible M (fun a => outer_model (t a)) hq) hn hq hc bound hI hp

end GI.RAM.QuarticProjection.Listed.Spread
