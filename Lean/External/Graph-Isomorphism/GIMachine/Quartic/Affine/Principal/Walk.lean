module

public import GIMachine.Quartic.Affine.Principal.Step
public import GIMachine.Quartic.Affine.Principal.Inside

@[expose] public section

/-!
# Runtime of the first active layer search

The fixed-length loop computes the exact scalar lower node. A final
step returns its first nonscalar upper node and the chosen atom. Every
iteration uses only the ambient packet and two lists of permutations.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine

namespace Cursor

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (ev : Evaluates) (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (K : ∀ a, (M a).NormalNode) (hk : ∀ a, ¬ (K a).group ≤ (M a).Scalars)
    (c : ∀ a, Cursor (M a) (K a))
    (hK : PermList Γ (fun a => (K a).gens.map (u a)))

include h v hK

theorem step (hc : PermList Γ (fun a => (c a).lower.gens.map (u a))) :
    PermList Γ (fun a => (head (K a) (hk a) (c a)).val.upper.gens.map (u a)) ∧
    Scan.Table Γ (fun a => u a (head (K a) (hk a) (c a)).val.seed) :=
  inside v h (fun a => (c a).lower) K (fun a => strict (K a) (hk a) (c a)) hc hK

include ev in
theorem walk :
    PermList Γ (fun a => (last (K a) (hk a)).lower.gens.map (u a)) := by
  let y := fun a i => (next (K a) (hk a))^[i] (start (K a))
  let w := fun a i => (Codec.permutation (m a)).list.put ((y a i).lower.gens.map (u a))
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have hc : PermList Δ (fun z => (y z.1 z.2).lower.gens.map (u z.1)) := Word.input Δ none
  have hz : PermList Δ (fun z => (K z.1).gens.map (u z.1)) :=
    Word.pull hK Prod.fst some (fun _ _ => rfl)
  have hd : Data Δ (M := fun z => M z.1) (fun z => u z.1) (fun z => x z.1) :=
    h.pull Prod.fst some (fun _ _ => rfl)
  let V := fun z : α × ℕ => v z.1
  let L := fun z : α × ℕ => K z.1
  let H := fun z : α × ℕ => hk z.1
  let C := fun z : α × ℕ => y z.1 z.2
  have hu := (step hd V L H C hz hc).1
  have q := h.degree.mul h.degree
  have b := h.degree.add (Num.const Γ 1)
  have size := (q.add (Num.const Γ 1)).add (q.mul (b.mul b))
  have count : Num Γ (fun a => Fintype.card (P a) ^ 2) := by
    apply q.congr
    intro a
    rw [(v a).size,pow_two]
  have init : Word Γ (fun a => w a 0) := PermList.empty m
  apply Word.iterate (v := w) init count _ size
    (fun a i _ => endpoint_bound (M a) (u a) (v a) (y a i).lower)
  apply Word.congr (move ev hd V L H C hc hu)
  intro z
  dsimp only [w,C,L,H,y]
  rw [Function.iterate_succ_apply']

include ev in
theorem layer :
    PermList Γ (fun a => (last (K a) (hk a)).lower.gens.map (u a)) ∧
    PermList Γ (fun a =>
      (head (K a) (hk a) (last (K a) (hk a))).val.upper.gens.map (u a)) ∧
    Scan.Table Γ (fun a => u a (head (K a) (hk a) (last (K a) (hk a))).val.seed) := by
  have ht := walk ev h v K hk hK
  exact ⟨ht,step h v K hk _ hK ht⟩

end Cursor
end GI.RAM.First.Quartic.Inflation.Affine.Principal
