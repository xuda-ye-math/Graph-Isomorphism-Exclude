module

public import Isomorphism.LogSquared.RelativeRAM.Table.Gate

@[expose] public section

/-! # Testing each operand before forwarding the physical request -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

variable {α : Type} {Γ : Formula.Context α} {x : α → Fiber}
open GI.RAM.ShortRead

abbrev Fiber.coset (x : Fiber) (a : x.Coset) := Pullback.coset x.D.base.action a

def Occupied (Γ : Formula.Context α) (x : α → Fiber) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a b : ∀ i, (x (e i)).Coset,
      Word Δ (fun i => (x (e i)).coset (a i)) →
      Word Δ (fun i => (x (e i)).coset (b i)) →
      Plays Δ (fun i => (x (e i)).X.script ((x (e i)).request (a i) (b i)))
        (fun i => (x (e i)).reply ((x (e i)).back (a i) (b i)
          ((x (e i)).X.f ((x (e i)).request (a i) (b i)))))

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

theorem occupied_meet (h : Occupied Γ x) (valid : ∀ i q, Wide.valid q ((x i).X.f q))
    (a b : ∀ i, (x i).Value)
    (ha : Word Γ (fun i => (x i).reply (a i)))
    (hb : Word Γ (fun i => (x i).reply (b i))) :
    Plays Γ (fun i => (x i).X.log ((x i).meet (a i) (b i)))
      (fun i => (x i).result ((x i).meet (a i) (b i))) := by
  apply Plays.option (empty (x := x) a ha)
  · intro β f nf
    apply (Plays.done (Word.bit (Γ.reindex f) false)).congr
    · intro i
      rw [nf]
      rfl
    · intro i
      rw [nf]
      rfl
  intro β f y hy
  apply Plays.option ((empty (x := x) b hb).reindex f)
  · intro γ g ng
    apply (Plays.done (Word.bit ((Γ.reindex f).reindex g) false)).congr
    · intro i
      rw [hy,ng]
      rfl
    · intro i
      rw [hy,ng]
      rfl
  intro γ g z hz
  let e := f ∘ g
  have left := (someWord (x := fun i => x (f i)) (fun i => a (f i)) y (ha.reindex f) hy).reindex g
  have right := someWord (x := fun i => x (e i)) (fun i => b (e i)) z (hb.reindex e) hz
  apply Plays.congr (h (Δ := Γ.reindex e) (e := e) ⟨id,fun _ _ => rfl⟩
    (fun i => y (g i)) z left right)
  · intro i
    dsimp only [e,Function.comp_apply]
    rw [hy,hz,Fiber.script]
  · intro i
    dsimp only [e,Function.comp_apply]
    rw [hy,hz,Fiber.result_eq _ _ _ (valid _)]

theorem Occupied.meets (h : Occupied Γ x) (valid : ∀ i q, Wide.valid q ((x i).X.f q)) :
    Meets Γ x := by
  intro β Δ e inc
  apply occupied_meet _ (fun i => valid (e i))
  intro γ Θ f sub
  exact h (e := e ∘ f) ⟨sub.port ∘ inc.port,fun j b => (sub.value _ b).trans (inc.value j (f b))⟩

end GI.LogSquared.Wide.Wire.RelativeRun
end
