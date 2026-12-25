module

public import GIReduce.Bound.LogSquared.Boards.Motion
public import GIReduce.Bound.LogSquared.Marks.Bound

@[expose] public section

/-!
# Polynomial row width for the actual selected motion
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Boards
open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover
open GI.Abelian.Heavy.Compute.Central GI.Faithful Subgroup Function

variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    {n : ℕ} {C : Chart H Q I n} (h : C.Valid q π e)
    {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal] (ha : ∀ i, Heavy.Accept (E i))

    {T : Type} [Group T] (M : Match.Common π e T)

variable (l : List H) (hl : listGroup l = ⊤)

open GI.Simple
variable {d : ℕ} (hg : GammaHat d G)

omit [DecidableEq H] [∀ i, Finite (K i)] in
private theorem coordinate_class (e : π.ker ≃* (∀ i, K i)) (hg : GammaHat d G) (i : I) :
    GammaHat d (K i) := by
  let f := (Pi.evalMonoidHom K i).comp e.toMonoidHom
  have hf : Surjective f := fun t => ⟨e.symm (Pi.mulSingle i t),by simp [f]⟩
  exact GammaHat.of_surjective f hf (hg.subgroup π.ker)

include hg in
theorem embeds (y : Slot (h.board ha)) : EmbedsSym d (Atom y) := by
  obtain ⟨i,a⟩ := y
  obtain ⟨hA,hW⟩ := h.board_spec ha i
  exact (h.board ha i).atom_embeds (h.entry_onto i) hA hW (coordinate_class e hg i) a

variable (main : GI.CFSG)

include hg main in
theorem local_size (i : I) :
    count (system h ha M l hl) i ≤ span d * Nat.clog 2 (Nat.card (K i)) := by
  obtain ⟨hA,hW⟩ := h.board_spec ha i
  exact (size _ i (embeds h ha hg) main).trans (Nat.mul_le_mul_left _
    ((h.board ha i).counts (h.entry_onto i) hA hW (ha i)).1)

include hg main in
theorem width_log {s : ℕ} (hs : ∀ i, Nat.clog 2 (Nat.card (K i)) ≤ s) :
    rowWidth h ha M l hl ≤ (d+2)^Marks.exponent * s := by
  apply width_le
  intro i
  exact (local_size h ha M l hl hg main i).trans (Nat.mul_le_mul (Marks.narrow d) (hs i))

end GI.LogSquared.Boards
end
