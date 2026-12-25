module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Step

@[expose] public section

/-!
# Reading a requested chief denominator by replay
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}

variable (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
    (hs : ∀ i, (M i).action.Simple) (hn : ∀ i, 0 < (M i).dimension)
    (refines : Refines)

include h v refines

theorem denominator (k : α → ℕ) (hk : Num Γ k) :
    PermList Γ (fun i => (node (M i) (hs i) (hn i) (k i)).gens.map (u i)) := by
  let q := fun i n => node (M i) (hs i) (hn i) n
  let w := fun i n => (Codec.permutation (m i)).list.put ((q i n).gens.map (u i))
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have hd : Data Δ (M := fun z => M z.1) (fun z => u z.1) (fun z => x z.1) :=
    h.pull Prod.fst some (fun _ _ => rfl)
  have old : PermList Δ (fun z => (q z.1 z.2).gens.map (u z.1)) := Word.input Δ none
  have go : Word Δ (fun z => w z.1 (z.2+1)) := by
    apply Word.congr (step hd (fun z => v z.1) (fun z => hs z.1) (fun z => hn z.1)
      (fun z => q z.1 z.2) old refines)
    intro z
    simp only [w,q,node,Function.iterate_succ_apply']
  have hsquare := (h.degree.mul h.degree).congr (fun i => (pow_two (m i)).symm)
  have hsize : ∀ i n, n ≤ k i → (w i n).length ≤ Atom.Probe.space (m i) ((m i)^2) := by
    intro i n _
    apply Atom.Probe.list_size
    rw [List.length_map, ← (v i).size]
    exact (q i n).short
  have hw : Word Γ (fun i => w i 0) := PermList.empty m
  exact Word.iterate (v := w) hw hk go (Atom.Probe.space_num h.degree hsquare) hsize

theorem searchWord : Word Γ (fun i =>
    report (u i) (search (M i) (hs i) (hn i)).answer.getLeft?) := by
  let k := fun i => Fintype.card (P i) ^ 2
  have hk : Num Γ k := (h.degree.mul h.degree).congr (fun i => by
    simp only [k,pow_two,(v i).size])
  let B := fun i => node (M i) (hs i) (hn i) (k i)
  apply (reported h v hs hn B (denominator h v hs hn refines k hk)).congr
  intro i
  rw [search_interruption]

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
