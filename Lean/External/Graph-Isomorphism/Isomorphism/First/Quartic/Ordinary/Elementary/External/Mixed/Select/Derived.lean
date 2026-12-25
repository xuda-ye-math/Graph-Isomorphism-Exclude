module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Run
public import GIMachine.First.Affine.Chart.Locate.Subgroup.Derived

@[expose] public section

/-!
# The exact derived list in a second faithful representation

Selection uses a larger permutation table than the semantic point
action. The number of passes in each normal closure must still be
the square of the original degree. Every compression is transported
by membership equivalence, so the order of the list is preserved.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

variable {α : Type} {Γ : Formula.Context α} {n b : α → ℕ}
    {s l : ∀ i, List (Perm (n i))}

theorem passes_at (hn : Num Γ n) (hb : Num Γ b)
    (hs : PermList Γ s) (hl : PermList Γ l) :
    PermList Γ (fun i => Image.passes (s i) (l i) (b i)) := by
  let w := fun i j => (Codec.permutation (n i)).list.put (Image.passes (s i) (l i) j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have old : PermList Δ (fun z => Image.passes (s z.1) (l z.1) z.2) := Word.input Δ none
  have src : PermList Δ (fun z => s z.1) := Word.pull hs Prod.fst some (fun _ _ => rfl)
  have size : Num Δ (fun z => n z.1) := hn.pull Prod.fst some (fun _ _ => rfl)
  have q := hn.mul hn
  have a := hn.add (Num.const _ 1)
  have limit := (q.add (Num.const _ 1)).add (q.mul (a.mul a))
  exact Word.iterate (v := w) (hl.compressed hn) hb
    ((src.expand old size).compressed size) limit (fun i j _ => passes_bound (s i) (l i) j)

variable {S P : α → Type} [∀ i, Group (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    (ρ : ∀ i, RightAction (S i) (P i)) (ps : ∀ i, List (P i))
    (f : ∀ i, S i →* Perm (n i))
    (hρ : ∀ i, Function.Injective (ρ i).toPerm) (hp : ∀ i x, x ∈ ps i)
    (hf : ∀ i, Function.Injective (f i))
    (hn : Num Γ n) (hP : Num Γ (fun i => Fintype.card (P i)))
    (s : ∀ i, List (S i)) (hs : PermList Γ (fun i => (s i).map (f i)))

include hρ hp hf hn hs

theorem compact :
    PermList Γ (fun i => (compressWith (Sift.fastMember (ρ i) (ps i)) (s i)).map (f i)) := by
  apply Word.congr (hs.compressed hn)
  intro i
  exact congrArg (Codec.permutation _).list.put (Window.compress_map (f i) (hf i)
    (Sift.fastMember_correct _ (hρ i) _ (hp i)) groupMember_spec (s i))

include hP

theorem derived (k : α → ℕ) (hk : Num Γ k) :
    PermList Γ (fun i => (NormalList.derived (ρ i) (ps i) (s i) (k i)).map (f i)) := by
  let d := fun i j => NormalList.derived (ρ i) (ps i) (s i) j
  let w := fun i j => (Codec.permutation (n i)).list.put ((d i j).map (f i))
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have old : PermList Δ (fun z => (d z.1 z.2).map (f z.1)) := Word.input Δ none
  have src : PermList Δ (fun z => (s z.1).map (f z.1)) :=
    Word.pull hs Prod.fst some (fun _ _ => rfl)
  have sz : Num Δ (fun z => n z.1) := hn.pull Prod.fst some (fun _ _ => rfl)
  have hb := (hP.mul hP).pull (Δ := Δ) Prod.fst some (fun _ _ => rfl)
  have step : Word Δ (fun z => w z.1 (z.2+1)) := by
    apply Word.congr (passes_at sz hb src (old.commutators old sz))
    intro z
    unfold w d
    rw [NormalList.derived,NormalList.bracket,NormalList.compute,
      passes_map _ (hρ z.1) _ (hp z.1) _ (hf z.1),Atom.Grow.commutators_map]
  refine Word.iterate (v := w) (compact ρ ps f hρ hp hf hn s hs) hk step
    (Atom.Probe.space_num hn (hP.mul hP)) ?_
  intro i j _
  apply Atom.Probe.list_size
  rw [List.length_map,← Nat.card_eq_fintype_card]
  exact NormalList.derived_length _ _ _ (hρ i) (hp i) j

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

