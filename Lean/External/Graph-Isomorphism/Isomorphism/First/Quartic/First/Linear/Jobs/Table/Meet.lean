module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Intersection

@[expose] public section

/-!
# Replaying the pair operation

Both operands are tested before issuing the single question. A failed
operand has an empty script. A successful pair forwards exactly its
assigned script before decoding the returned coset.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Session

variable (x : Session)

abbrev Coset := GeneratorCoset x.G
abbrev Value := Answer x.G
abbrev coset (a : x.Coset) := Pullback.coset x.R.action a
abbrev reply (a : x.Value) := Pullback.reply x.R.action a
abbrev send (hd : 1 ≤ x.d) (a b : x.Coset) := Pair.send x.R hd a b x.r x.t
abbrev meet (hd : 1 ≤ x.d) (a b : x.Value) := Pair.meet x.R hd x.r x.t a b

abbrev pair (hd : 1 ≤ x.d) (a b : x.Coset) : x.Request :=
  ⟨(Pair.request hd a b).overBase,(Pair.request hd a b).allowed _ _⟩

theorem visible_send (hd : 1 ≤ x.d) (a b : x.Coset) :
    x.visible (x.send hd a b) = x.script (x.pair hd a b) := by
  change [x.pair hd a b].flatMap x.script = _
  rw [List.flatMap_cons,List.flatMap_nil,List.append_nil]

end Session

variable {α β : Type} {Γ : Context α} {x : α → Session}

structure Base (Γ : Context α) (x : α → Session) : Prop where
  degree : Num Γ (fun i => (x i).s)
  gens : PermList Γ (fun i => (x i).R.gens.map (x i).R.action)

namespace Base

variable (h : Base Γ x)

include h in
theorem pull {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j b, Δ.val (r j) b = Γ.val j (e b)) :
    Base Δ (fun i => x (e i)) :=
  ⟨h.degree.pull e r he,h.gens.pull e r he⟩

include h in
theorem reindex (e : β → α) : Base (Γ.reindex e) (fun i => x (e i)) :=
  h.pull e id (fun _ _ => rfl)

include h in
theorem send (hd : ∀ i, 1 ≤ (x i).d) (a b : ∀ i, (x i).Coset)
    (ha : Word Γ (fun i => (x i).coset (a i)))
    (hb : Word Γ (fun i => (x i).coset (b i)))
    (port : Handles Γ x (fun i => (x i).used ((x i).send (hd i) (a i) (b i)))) :
    Executes Γ x (fun i => (x i).send (hd i) (a i) (b i)) := by
  let w := fun i => (x i).pair (hd i) (a i) (b i)
  have ask := port.ask w (fun _ => List.mem_cons_self ..)
    (pairWord (fun i => (x i).R) hd a b h.degree h.gens ha hb)
  have read := ask.finish (v := fun i => (x i).result ((x i).send (hd i) (a i) (b i)))
    (fun e seen => pairRead (fun i => (x (e i)).R) (fun i => hd (e i))
      (fun i => a (e i)) (fun i => b (e i)) (h.degree.reindex e)
      (fun i => (x (e i)).f (w (e i))) seen)
  exact read.congr (fun i => ((x i).visible_send (hd i) (a i) (b i)).symm) (fun _ => rfl)

theorem empty (a : ∀ i, (x i).Value) (ha : Word Γ (fun i => (x i).reply (a i))) :
    Num Γ (fun i => bit (a i = none)) :=
  emptyBit (fun i => (x i).reply) ha (fun _ => rfl) (fun _ _ => rfl)

theorem someWord (a : ∀ i, (x i).Value) (z : ∀ i, (x i).Coset)
    (ha : Word Γ (fun i => (x i).reply (a i))) (hz : ∀ i, a i = some (z i)) :
    Word Γ (fun i => (x i).coset (z i)) := by
  apply (ha.drop (Num.const Γ 1)).congr
  intro i
  rw [hz]
  rfl

include h in
theorem meet (hd : ∀ i, 1 ≤ (x i).d) (a b : ∀ i, (x i).Value)
    (ha : Word Γ (fun i => (x i).reply (a i)))
    (hb : Word Γ (fun i => (x i).reply (b i)))
    (port : Handles Γ x (fun i => (x i).used ((x i).meet (hd i) (a i) (b i)))) :
    Executes Γ x (fun i => (x i).meet (hd i) (a i) (b i)) := by
  apply Plays.option (empty (x := x) a ha)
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
  apply Plays.option ((empty (x := x) b hb).reindex f)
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
  have left := (someWord (x := fun i => x (f i)) (fun i => a (f i)) y (ha.reindex f) hy).reindex g
  have right := someWord (x := fun i => x (e i)) (fun i => b (e i)) z (hb.reindex e) hz
  have present := (h.reindex e).send (fun i => hd (e i)) (fun i => y (g i)) z left right
  have sends : Handles (Γ.reindex e) (fun i => x (e i))
      (fun i => (x (e i)).used ((x (e i)).send (hd (e i)) (y (g i)) (z i))) := by
    intro δ Δ k r hr w hw
    apply port (e ∘ k) r hr w
    intro i
    dsimp only [e,Function.comp_apply]
    rw [hy,hz]
    exact hw i
  apply Plays.congr (present sends)
  · intro i
    dsimp only [e,Function.comp_apply]
    rw [hy,hz]
    rfl
  · intro i
    dsimp only [e,Function.comp_apply]
    rw [hy,hz]
    rfl

end Base
end GI.Quartic.TableRAM
