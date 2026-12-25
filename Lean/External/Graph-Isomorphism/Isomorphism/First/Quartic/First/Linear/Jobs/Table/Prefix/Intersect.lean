module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Plain

@[expose] public section

/-!
# A shared one-block intersection through a local relay

A missing coset terminates without a request. Otherwise the common
leaf route receives a wreath problem with one block. Projecting the
answer removes the fixed point and compresses the generator list.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

namespace SessionPort

variable {α : Type} {Γ : Context α} {x : α → Session}

theorem oneCoset (a : ∀ i, (x i).Coset) (hs : Num Γ (fun i => (x i).s))
    (ha : Word Γ (fun i => (x i).coset (a i))) :
    Word Γ (fun i => Pullback.coset (Blocks.number (x i).R 1)
      ((a i).project (Pair.embed (x i).G))) := by
  apply Word.congr (paddedWord (fun i => (x i).R) a hs ha)
  exact fun i => padded (x i).R ((a i).project (Pair.embed (x i).G))

theorem intersect (hd : ∀ i, 1 ≤ (x i).d) (a b : ∀ i, (x i).Coset)
    (ha : Word Γ (fun i => (x i).coset (a i)))
    (hb : Word Γ (fun i => (x i).coset (b i)))
    (port : Plain Γ x (fun i => (x i).used ((x i).send (hd i) (a i) (b i)))) :
    Executes Γ x (fun i => (x i).send (hd i) (a i) (b i)) := by
  let w := fun i => (x i).pair (hd i) (a i) (b i)
  have ask := port.send (Δ := Γ) id ⟨id,fun _ _ => rfl⟩
    (fun i => Pair.request (hd i) (a i) (b i)) (fun _ => List.mem_cons_self ..)
    (Num.const Γ 1) (oneCoset (x := x) a port.size ha) (oneCoset (x := x) b port.size hb)
  have read := ask.finish (v := fun i => (x i).result ((x i).send (hd i) (a i) (b i)))
    (fun e seen => pairRead (fun i => (x (e i)).R) (fun i => hd (e i))
      (fun i => a (e i)) (fun i => b (e i)) (port.size.reindex e)
      (fun i => (x (e i)).f (w (e i))) seen)
  exact read.congr (fun i => ((x i).visible_send (hd i) (a i) (b i)).symm) (fun _ => rfl)

theorem meet (hd : ∀ i, 1 ≤ (x i).d) (a b : ∀ i, (x i).Value)
    (ha : Word Γ (fun i => (x i).reply (a i)))
    (hb : Word Γ (fun i => (x i).reply (b i)))
    (port : Plain Γ x (fun i => (x i).used ((x i).meet (hd i) (a i) (b i)))) :
    Executes Γ x (fun i => (x i).meet (hd i) (a i) (b i)) := by
  apply Plays.option (Base.empty (x := x) a ha)
  · intro β f nf
    apply (Plays.done (Word.bit (Γ.reindex f) false)).congr
    · intro i
      dsimp only
      rw [nf]
      rfl
    · intro i
      dsimp only
      rw [nf]
      rfl
  intro β f y hy
  apply Plays.option ((Base.empty (x := x) b hb).reindex f)
  · intro γ g ng
    apply (Plays.done (Word.bit ((Γ.reindex f).reindex g) false)).congr
    · intro i
      dsimp only
      rw [hy,ng]
      rfl
    · intro i
      dsimp only
      rw [hy,ng]
      rfl
  intro γ g z hz
  let e := f ∘ g
  have left := (Base.someWord (x := fun i => x (f i)) (fun i => a (f i)) y (ha.reindex f) hy).reindex g
  have right := Base.someWord (x := fun i => x (e i)) (fun i => b (e i)) z (hb.reindex e) hz
  have sends : Plain (Γ.reindex e) (fun i => x (e i))
      (fun i => (x (e i)).used ((x (e i)).send (hd (e i)) (y (g i)) (z i))) := by
    apply (port.reindex e).restrict
    intro i q hq
    dsimp only [e,Function.comp_apply]
    rw [hy,hz]
    exact hq
  apply Plays.congr (intersect (fun i => hd (e i)) (fun i => y (g i)) z left right sends)
  · intro i
    dsimp only [e,Function.comp_apply]
    rw [hy,hz]
    rfl
  · intro i
    dsimp only [e,Function.comp_apply]
    rw [hy,hz]
    rfl

end SessionPort
end GI.Quartic.TableRAM.Primitive

