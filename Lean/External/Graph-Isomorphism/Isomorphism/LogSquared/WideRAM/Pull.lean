module

public import Isomorphism.LogSquared.WideRAM.Columns

@[expose] public section

/-!
# From a short reply to the original coset

The negative tag is preserved. On success, lifting is carried out in
the paired action, then projected, then closed under the old kernel.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Faithful.Linked.Presented.Side (productAction productAction_injective)
open GI.RAM.First.Atom.Pointwise

variable {H : α → Type} [∀ i, Group (H i)] {m n : α → ℕ}
    (u : ∀ i, G i →* Perm (m i)) (v : ∀ i, H i →* Perm (n i))
    (θ : ∀ i, G i →* H i) (l : ∀ i, List (H i)) (x : ∀ i, GeneratorCoset (G i))
    (hm : Num Γ m) (hn : Num Γ n)
    (hu : ∀ i, Function.Injective (u i)) (hv : ∀ i, Function.Injective (v i))
    (b : ∀ i, Option (GeneratorCoset (H i)))
    (hl : PermList Γ (fun i => (l i).map (v i)))
    (hx : Word Γ (fun i => Pullback.coset (u i) (x i)))
    (ht : Word Γ (fun i => Pullback.coset ((v i).comp (θ i)) (x i)))
    (hb : Word Γ (fun i => Pullback.reply (v i) (b i)))

include hm hn hl hx ht hb

theorem back_word :
    Word Γ (fun i => Pullback.reply (u i)
      (Change.back (θ i) (l i) (x i) (u i) (v i) (hu i) (hv i) (b i))) := by
  let z := fun i => Change.paired (θ i) (l i) (x i)
  let π := fun i => MonoidHom.snd (G i) (H i)
  let m := fun i => productAction (u i) (v i)
  let inj := fun i => productAction_injective (u i) (v i) (hu i) (hv i)
  let c := fun i => (b i).getD ⟨[],1⟩
  let r := fun i => Lifts.compute (m i) (v i) (inj i) (hv i) (π i) (z i).generators
  have h := Pullback.pull m v inj hv π z c (hm.add hn) hn
    (coupled_word u v θ l x hm hn hl hx ht)
    (second_word_of_graph v θ l x hn hl ht) (Pullback.content v b hn hb)
  have a := unequal_first_word u v hm hn (fun i => (r i).pull (z i).rep (c i)) h
  apply (hb.iteTop ((Word.bit Γ true).append a) (Word.bit Γ false)).congr
  intro i
  dsimp only [c]
  cases b i <;> rfl

theorem restore_word (rels : ∀ i, List (G i))
    (hr : PermList Γ (fun i => (rels i).map (u i))) :
    Word Γ (fun i => Pullback.reply (u i)
      (Change.restore (θ i) (l i) (x i) (rels i) (u i) (v i) (hu i) (hv i) (b i))) := by
  let z := fun i => Change.back (θ i) (l i) (x i) (u i) (v i) (hu i) (hv i) (b i)
  have h := back_word u v θ l x hm hn hu hv b hl hx ht hb
  have a := close_word u rels (fun i => (z i).getD ⟨[],1⟩) hm hr (Pullback.content u z hm h)
  apply (h.iteTop ((Word.bit Γ true).append a) (Word.bit Γ false)).congr
  intro i
  change ((if (Pullback.reply (u i) (z i)).headD false then _ else _) =
    Pullback.reply (u i) ((z i).map (Change.close (rels i))))
  cases z i <;> rfl

end GI.LogSquared.Wide.Wire
end
