module

public import Isomorphism.LogSquared.FrameRAM.LabelWalk

@[expose] public section

/-! # Testing one label by translating its first displayed element -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
variable {α : Type} {Γ : Formula.Context α}
    {I S Y : α → Type} {T : ∀ i, I i → Type} [∀ i, Group (S i)]
    [∀ i j, Group (T i j)] [∀ i j, Fintype (T i j)] [∀ i j, DecidableEq (T i j)]
    {d : ∀ i, RegularOrder (T i) (Y i)} (h : RegularOrder.Read Γ d)
    (u : ∀ i, S i →* Full (T i) (Y i))

include h
omit [∀ i j, Fintype (T i j)] [∀ i j, DecidableEq (T i j)] in
theorem label_matches (j : ∀ i, I i) (hj : Num Γ (fun i => Roster.rank (d i).sites (j i))) :
    Seed.Matches Γ (fun i => test (label (u i) (j i))) (fun _ => 1)
      (fun i => (d i).action.comp (u i)) := by
  intro β Δ e r hr a b ha hb
  have inc : Inclusion Γ Δ e := ⟨r,hr⟩
  have m := h.pull inc
  let t := fun i => (d (e i)).labels (j (e i))
  let x := fun i => (t i).rows.get ⟨0,Nat.zero_lt_of_lt (Roster.position (t i) 1).isLt⟩
  have hx : Num Δ (fun i => Roster.rank (t i) (x i)) :=
    (Num.const Δ 0).congr fun i => (Roster.rank_at (t i)
      ⟨0,Nat.zero_lt_of_lt (Roster.position (t i) 1).isLt⟩).symm
  have l := m.translate (fun i => u (e i) (a i)) ha (fun i => j (e i)) (hj.weaken inc) x hx
  have q := m.translate (fun i => u (e i) (b i)) hb (fun i => j (e i)) (hj.weaken inc) x hx
  apply (bit_eq_num l q).congr
  intro i
  apply congrArg bit
  apply propext
  rw [anchor,anchor,(Roster.rank_inj (t i)).eq_iff,mul_right_inj,inv_inj]
  rfl

theorem encoded (hu : ∀ i, Function.Injective (u i))
    (p : ∀ i, Coupling.Pair (S i))
    (hl : Word Γ (fun i => Pullback.coset ((d i).action.comp (u i)) (p i).left))
    (hr : Word Γ (fun i => Pullback.coset ((d i).action.comp (u i)) (p i).right)) :
    Word Γ (fun i => Pullback.reply (Wreath.square ((d i).action.comp (u i)))
      (listed (d i).sites (label (u i)) (p i))) := by
  apply walk (fun i => (d i).action.comp (u i)) (fun i => (d i).faithful.comp (hu i))
    (fun i => (d i).sites) (fun i => label (u i)) p h.degree h.count _ hl hr
  intro β Δ e inc j hj
  refine ⟨(h.size inc j hj).congr ?_,?_⟩
  · intro i
    exact (Fintype.card_fin _).symm.trans
      (Fintype.card_congr (RegularOrder.number _).symm)
  exact label_matches (h.pull inc) (fun i => u (e i))
    (fun i => (d (e i)).sites.rows.get (j i))
    (hj.congr fun i => (Roster.rank_at _ (j i)).symm)

end GI.LogSquared.FrameRAM.ListedPair
end
