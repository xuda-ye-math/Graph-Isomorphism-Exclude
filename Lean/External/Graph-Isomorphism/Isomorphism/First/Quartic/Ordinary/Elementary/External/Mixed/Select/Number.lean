module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Labels

@[expose] public section

/-!
# Tables from representative comparisons

The unique match in the pruned list determines the numerical label.
To compute the induced permutation at a label, read its representative
and multiply on the right by the inverse of the given element.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

variable {α β : Type} {Γ : Formula.Context α} {L : α → Labels}

structure Numbered (Γ : Formula.Context α) (L : α → Labels) : Prop where
  degree : Num Γ (fun i => (L i).n)
  source : PermList Γ (fun i => (L i).l.map (L i).u)
  same : Seed.Matches Γ (fun i => (L i).ρ) (fun i => (L i).x) (fun i => (L i).u)

namespace Numbered

variable (h : Numbered Γ L)
include h

theorem pull {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j z, Δ.val (r j) z = Γ.val j (e z)) :
    Numbered Δ (fun z => L (e z)) := by
  refine ⟨h.degree.pull e r he,Word.pull h.source e r he,?_⟩
  intro γ Ξ f s hf
  exact h.same Ξ (e ∘ f) (s ∘ r) (fun j z => (hf _ _).trans (he _ _))

theorem liftFin (k : α → ℕ) : Numbered (Γ.bindFin k) (fun z => L z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem kept : PermList Γ (fun i => (L i).reps.map (L i).u) :=
  Seed.prune (fun i => (L i).ρ) (fun i => (L i).x) (fun i => (L i).u)
    (fun i => (L i).l) h.degree h.source h.same

theorem size : Num Γ (fun i => (L i).m) :=
  (Atom.Probe.count (l := fun i => (L i).reps) (f := fun i => (L i).u)
    h.kept).congr (fun i => (L i).length)

theorem representative (j : ∀ i, Fin (L i).m) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (L i).u ((L i).atRank (j i))) :=
  Atom.Probe.get (l := fun i => (L i).reps) (f := fun i => (L i).u)
    h.kept h.degree (i := fun i => (j i).cast (L i).length.symm) hj

theorem number (g : ∀ i, (L i).H) (hg : Scan.Table Γ (fun i => (L i).u (g i))) :
    Num Γ (fun i => ((L i).number ((L i).point (g i))).val) := by
  let m := fun i => (L i).m
  have hq := (h.liftFin m).representative Sigma.snd (Num.finIndex Γ m)
  apply Solvable.uniqueValue h.size (fun i => ((L i).number ((L i).point (g i))).isLt)
  apply (h.same (Γ.bindFin m) Sigma.fst some (fun _ _ => rfl)
    (fun z => (L z.1).atRank z.2) (fun z => g z.1) hq (hg.liftFin m)).congr
  intro z
  exact congrArg bit (propext ((L z.1).atRank_test _ _))

theorem action (g : ∀ i, (L i).H) (hg : Scan.Table Γ (fun i => (L i).u (g i))) :
    Scan.Table Γ (fun i => (L i).label (g i)) := by
  let m := fun i => (L i).m
  have hq := (h.liftFin m).representative Sigma.snd (Num.finIndex Γ m)
  apply Scan.table h.size
  have he := hq.mul ((hg.inv h.degree).liftFin m) (h.degree.liftFin m)
  have hw := (h.liftFin m).number (fun z => (L z.1).atRank z.2 * (g z.1)⁻¹)
    (Word.congr he (fun z => by simp only [map_mul,map_inv]))
  exact hw.congr (fun z => congrArg Fin.val ((L z.1).move _ _).symm)

theorem convert : Convert Γ (fun i => (L i).u) (fun i => (L i).label) := by
  refine ⟨h.degree,?_⟩
  intro β Δ e r he g hg
  exact (h.pull e r he).action g hg

end Numbered
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

