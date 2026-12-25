module

public import GIMachine.Quartic.Affine.Advance.Even
public import GIMachine.Quartic.Affine.Advance.Map

@[expose] public section

/-!
# Building a retained cover from the numbered quotient

Apply the known quotient homomorphism to each chosen subgroup
generator. The trailing permutation is its action on the letters.
This preserves both the order and the multiplicities of chosen lifts.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

namespace Retained

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {K : ∀ a, (M a).NormalNode} {a R : α → ℕ}
    {n q : α → ℕ}

theorem pack (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
    (C : ∀ i, (M i).Packet (K i)) (f : ∀ i, (M i).G →* Wreath (Perm (n i)) (Fin (q i)))
    (hn : Num Γ n) (hq : Num Γ q) (hl : ∀ i, 5 ≤ n i)
    (hd : ∀ i, (C i).data = Payload.even (f i) (hl i))
    (hc : PermList Γ (fun i => (C i).chosen.gens.map (u i)))
    (hf : PermList Γ (fun i => (M i).gens.map
      ((Wreath.numbered (q i) (MonoidHom.id _)).comp (f i)))) :
    Covered Γ u (fun i => (C i).cover) := by
  let l := fun i => (C i).chosen.gens
  let k := fun i => (l i).length
  let g := fun z : Σ i, Fin (k i) => (l z.1).get z.2
  have inside (z : Σ i, Fin (k i)) : g z ∈ (Payload.even (f z.1) (hl z.1)).support := by
    rw [← hd z.1]
    exact (C z.1).inside ((C z.1).chosen.generated.le (Subgroup.subset_closure
      (List.get_mem (l z.1) z.2)))
  have hg := Atom.Probe.entries (l := l) (f := fun i => u i) hc h.degree
  have hk := Atom.Probe.count (l := l) (f := fun i => u i) hc
  let w := fun i => (Wreath.numbered (q i) (MonoidHom.id _)).comp (f i)
  have ht := mapAt (h.liftFin k) (fun z => v z.1) (fun z => w z.1)
    ((hq.add (hq.mul hn)).liftFin k) (hf.liftFin k) g hg
  have rows := Atom.Probe.mapTables (l := l) (fun i => reading (Payload.even (f i) (hl i)))
    hk (tail (hn.liftFin k) (hq.liftFin k) ht
      (fun z => position (hl z.1) (f z.1) (g z) (inside z)))
  refine ⟨(hq.mul hn).congr ?_,hq.congr ?_,(colors hn hq hl).congr ?_,hc,?_⟩
  · intro i
    change _ = (C i).data.letters.count
    rw [hd i]
    rfl
  · intro i
    change _ = (C i).data.letters.colors
    rw [hd i]
    rfl
  · intro i
    change _ = BundleCode.colors (C i).data.letters
    rw [hd i]
    rfl
  · apply Word.congr rows
    intro i
    dsimp only
    rw [cover_letters]
    change _ = (Codec.permutation (C i).data.letters.count).list.put
      ((l i).map (reading (C i).data))
    rw [hd i]

end Retained
end GI.RAM.First.Quartic.Inflation.Affine.Principal
