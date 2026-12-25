module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Assembly.Correction

@[expose] public section

/-!
# Successive corrections in reverse roster order

Each step reads the current multiplier and one suffix of the original
roster. The suffix is reconstructed from its length. The only stored
state between two steps is the permutation being adjusted.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

namespace Pass

variable (x : Pass) (D : x.Supply)

abbrev count := (x.roster D).length

def progress (g : x.H) (i : ℕ) :=
  x.adjust D g ((x.roster D).drop (x.count D - i))

theorem start (g : x.H) : x.progress D g 0 = g := by
  rw [progress,Nat.sub_zero,List.drop_length]
  rfl

theorem done (g : x.H) :
    x.progress D g (x.count D) = x.adjust D g (x.roster D) := by
  rw [progress,Nat.sub_self,List.drop_zero]

theorem step (g : x.H) (i : Fin (x.count D)) :
    x.progress D g (i.val+1) =
      x.chosen D ((x.roster D).drop (i.rev.val+1)) ((x.roster D).get i.rev)
        (x.progress D g i.val) * x.progress D g i.val := by
  have he : x.count D - (i.val+1) = i.rev.val := by simp [Fin.rev]
  have hprev : x.count D - i.val = i.rev.val+1 := by omega
  rw [progress,he,List.drop_eq_getElem_cons i.rev.isLt,progress,hprev]
  rfl

end Pass

variable {α β : Type} {Γ : Formula.Context α} {x : α → Pass}
    {D : ∀ i, (x i).Supply}

namespace Supplied

variable (h : Supplied Γ x D)
include h

theorem correctOne (j : ∀ i, Fin ((x i).count (D i))) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, (x i).H) (hg : Scan.Table Γ (fun i => (x i).u (g i))) :
    Scan.Table Γ (fun i => (x i).u
      ((x i).chosen (D i) (((x i).roster (D i)).drop ((j i).val+1))
        (((x i).roster (D i)).get (j i)) (g i) * g i)) := by
  let l := fun i => (x i).roster (D i)
  have hn := h.known.scene.degree
  have ht := Atom.Probe.get (l := l) (f := fun i => (x i).u) h.roster hn (i := j) hj
  have hs : PermList Γ (fun i => ((l i).drop ((j i).val+1)).map (x i).u) := by
    apply Word.congr (Solvable.dropList hn h.roster (hj.add (Num.const _ 1)) (fun i => by
      rw [List.length_map]
      exact (j i).isLt))
    intro i
    simp only [l,List.map_drop]
  exact table_mul (fun i => (x i).u) _ _ hn
    (h.chosen (fun i => (l i).drop ((j i).val+1)) (fun i => (l i).get (j i)) g hs ht hg) hg

theorem adjust (g : ∀ i, (x i).H) (hg : Scan.Table Γ (fun i => (x i).u (g i))) :
    Scan.Table Γ (fun i => (x i).u ((x i).adjust (D i) (g i) ((x i).roster (D i)))) := by
  let n := fun i => (x i).count (D i)
  let w := fun i j => (Codec.permutation (x i).a.n).put
    ((x i).u ((x i).progress (D i) (g i) j))
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  have H : Supplied Δ (fun z => x z.1) (fun z => D z.1) :=
    (h.liftFin n).pull id some (fun _ _ => rfl)
  have hn : Num Γ n := Atom.Probe.count (l := fun i => (x i).roster (D i))
    (f := fun i => (x i).u) h.roster
  have hi : Num Δ (fun z => z.2.rev.val) := by
    apply (((hn.liftFin n).sub ((Num.finIndex Γ n).add (Num.const _ 1))).pull
      (Δ := Δ) id some (fun _ _ => rfl)).congr
    intro z
    dsimp only [id_eq]
    simp [Fin.rev]
  have old : Scan.Table Δ (fun z => (x z.1).u
      ((x z.1).progress (D z.1) (g z.1) z.2.val)) := Word.input Δ none
  have next : Word Δ (fun z => w z.1 (z.2.val + 1)) := by
    apply Word.congr (H.correctOne (fun z => z.2.rev) hi
      (fun z => (x z.1).progress (D z.1) (g z.1) z.2.val) old)
    intro z
    simp only [w,Pass.step (x z.1) (D z.1) (g z.1) z.2]
  have init : Word Γ (fun i => w i 0) := Word.congr hg (fun i => by simp only [w,Pass.start])
  have b := h.known.scene.degree.add (Num.const Γ 1)
  apply Word.congr (Word.iterateFin (v := w) init hn next (b.add (h.known.scene.degree.mul b))
    (fun _ _ _ => Codec.permutation_length_le _))
  intro i
  simp only [w,n,Pass.done]

end Supplied
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

