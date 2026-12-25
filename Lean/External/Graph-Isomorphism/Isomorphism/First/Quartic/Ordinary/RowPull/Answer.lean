module

public import Isomorphism.First.Quartic.Ordinary.RowPull.Restore
public import Isomorphism.First.Alternative.Short.Compress.Reply

@[expose] public section

/-!
# Restoring a projected call from the exact wire reply

The enlarged group is numbered faithfully. Undoing this numbering
on a reply needs no test of the reply's mathematical correctness.
The pullback then uses the original, unprojected state to retain the
correlation of the two sides.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Paired

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Linked GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {G Q Y : α → Type}
    [∀ i, Group (G i)] [∀ i, Group (Q i)] [∀ i, Group (Y i)]
    {d m s k n t : α → ℕ}
    (x : ∀ i, Presented (d i) (m i) (s i) (k i) (n i) (G i) (Q i))
    (R : ∀ i, Numbered (d i) (t i) (Y i))
    (f : ∀ i, Y i →* (x i).P.hull) (z : ∀ i, GeneratorCoset (Y i))

theorem coset_project (v : ∀ i, (x i).P.hull →* Perm (s i + n i))
    (hz : Word Γ (fun i => Pullback.coset ((v i).comp (f i)) (z i))) :
    Word Γ (fun i => Pullback.coset (v i) ((z i).project (f i))) := by
  apply hz.congr
  intro i
  simp only [Pullback.coset,GeneratorCoset.project,List.map_map]
  rfl

variable (ht : Num Γ t) (hsize : Num Γ (fun i => s i + n i))
    (hz : Word Γ (fun i => Pullback.coset (R i).action (z i)))
    (hp : Word Γ (fun i => Pullback.coset ((x i).permutation.comp (f i)) (z i)))
    (ho : Word Γ (fun i => Pullback.coset (x i).permutation (x i).old))

include ht hsize hz hp ho

theorem early_answer (hl : PermList Γ
      (fun i => (x i).relations.map (x i).permutation))
    (r : ∀ i, ((x i).request ((z i).project (f i))).Reply)
    (hr : Word Γ (fun i => ((x i).request ((z i).project (f i))).encodeReply (r i))) :
    Word Γ (fun i => Pullback.reply (R i).action ((x i).pull (R i) (f i) (z i) (r i))) := by
  let u := fun i => (z i).project (f i)
  have hraw : Word Γ (fun i => Pullback.reply (x i).permutation ((x i).raw (u i) (r i))) :=
    hr.congr fun i => congrArg (Payload.cosetCodec _).option.put
      ((x i).enlargement.recover_numbered (r i)).symm
  have hs := restored (fun i => (x i).enlargement) (fun i => (x i).relations)
    u (fun i => (x i).old) (fun i => (x i).raw (u i) (r i)) hsize hl
    (coset_project x f z (fun i => (x i).permutation) hp) ho hraw
  exact pull R (fun i => (x i).permutation) (fun i => (x i).permutation_injective)
    f z (fun i => (x i).restored (u i) (r i)) ht hsize hz hp hs

theorem late_answer [∀ i, Finite (G i)] {Φ : α → ℝ} (L : ∀ i, (x i).Late (Φ i))
    (hl : PermList Γ (fun i => (L i).relations.map (x i).permutation))
    (r : ∀ i, ((L i).request ((z i).project (f i))).Reply)
    (hr : Word Γ (fun i => ((L i).request ((z i).project (f i))).encodeReply (r i))) :
    Word Γ (fun i => Pullback.reply (R i).action ((L i).pull (R i) (f i) (z i) (r i))) := by
  let u := fun i => (z i).project (f i)
  have hraw : Word Γ (fun i => Pullback.reply (x i).permutation ((L i).raw (u i) (r i))) :=
    hr.congr fun i => congrArg (Payload.cosetCodec _).option.put
      ((x i).enlargement.recover_numbered (r i)).symm
  have hs := restored (fun i => (x i).enlargement) (fun i => (L i).relations)
    u (fun i => (x i).old) (fun i => (L i).raw (u i) (r i)) hsize hl
    (coset_project x f z (fun i => (x i).permutation) hp) ho hraw
  exact pull R (fun i => (x i).permutation) (fun i => (x i).permutation_injective)
    f z (fun i => (L i).restored (u i) (r i)) ht hsize hz hp hs

end GI.Quartic.OrdinaryRAM.Regular.Rows.Paired

