module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Distinct
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Roster.Rank
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Reading an ordered list through injective integer keys
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed

open Formula Image GI.RAM.Quartic.Spectral GI.RAM.First.Quartic.LabelScheme
open EvaluationRAM.Header

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {X Y : α → Type} {k : ∀ i, X i → ℕ} {l : ∀ i, List (X i)}

def coded (m : ℕ) := Codec.nat.put m ++ []

def Coded (Γ : Context α) {X : α → Type} (k : ∀ i, X i → ℕ) (l : ∀ i, List (X i)) :=
  Archive.Visible Γ (fun i => coded ∘ k i) l

namespace Coded

theorem number {m : α → ℕ} (h : Num Γ m) : Word Γ (fun i => coded (m i)) :=
  h.put.append (Word.const _ [])

theorem make (hn : Num Γ (fun i => (l i).length))
    (h : Num (Γ.bindFin fun i => (l i).length) (fun z => k z.1 ((l z.1).get z.2))) :
    Coded Γ k l :=
  Archive.visible (l := l) (f := fun i => coded ∘ k i) hn (number h)

variable (h : Coded Γ k l)
include h

theorem visible : Archive.Visible Γ (fun i => coded ∘ k i) l := h

theorem count : Num Γ (fun i => (l i).length) := h.visible.count

theorem weaken (inc : Inclusion Γ Δ e) :
    Coded Δ (fun i => k (e i)) (fun i => l (e i)) :=
  h.visible.pull e inc.port inc.value

theorem liftFin (m : α → ℕ) :
    Coded (Γ.bindFin m) (fun z => k z.1) (fun z => l z.1) :=
  h.visible.liftFin m

theorem get {x : ∀ i, X i} (hx : At Γ l x) : Num Γ (fun i => k i (x i)) := by
  obtain ⟨j,hj,eq⟩ := hx
  apply (h.visible.get j hj).headField.congr
  intro i
  rw [Function.comp_apply,eq i,coded,field_zero]

theorem entries : Num (Γ.bindFin fun i => (l i).length)
    (fun z => k z.1 ((l z.1).get z.2)) :=
  (h.liftFin _).get ⟨Sigma.snd,Num.finIndex Γ _,fun _ => rfl⟩

theorem find (inj : ∀ i, Function.Injective (k i)) (nd : ∀ i, (l i).Nodup)
    {x : ∀ i, X i} (hx : Num Γ (fun i => k i (x i))) (mem : ∀ i, x i ∈ l i) :
    At Γ l x := by
  choose j hit using fun i => List.mem_iff_get.mp (mem i)
  refine ⟨j,?_,hit⟩
  apply firstFin h.count (p := fun i a => k i ((l i).get a) = k i (x i))
    (bit_eq_num h.entries (hx.liftFin _)) j (fun i => congrArg (k i) (hit i))
  intro i a lt eq
  exact (ne_of_lt lt) (congrArg Fin.val ((nd i).get_inj_iff.mp
    (((inj i) eq).trans (hit i).symm)))

theorem dedup [∀ i, DecidableEq (X i)] (inj : ∀ i, Function.Injective (k i)) :
    Coded Γ k (fun i => (l i).dedup) := by
  let n := fun i => (l i).length
  let m := fun z : Σ i, Fin (n i) => n z.1
  apply h.visible.dedup
  apply (bit_eq_num (h.entries.liftFin m) (h.liftFin n).entries).congr
  exact fun z => congrArg bit (propext (inj z.1.1).eq_iff)

theorem append {s : ∀ i, List (X i)} (hs : Coded Γ k s) :
    Coded Γ k (fun i => l i ++ s i) :=
  Archive.Records.congr (Archive.Records.append h hs) fun _ => List.map_append.symm

end Coded

end GI.RAM.First.Quartic.Inflation.Affine.Mixed
