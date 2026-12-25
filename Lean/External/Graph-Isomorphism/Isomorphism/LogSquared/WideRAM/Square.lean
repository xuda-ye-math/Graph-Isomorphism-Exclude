module

public import Isomorphism.LogSquared.WideRAM.Generated
public import Isomorphism.First.Alternative.Short.Compress.Reply

@[expose] public section

/-!
# Constructing and interpreting the restricted faithful child

The smaller square has a different group but the same numbered domain.
Promotion to the original square therefore copies the reply verbatim.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

theorem request (p : ∀ i, GeneratorCoset (G i × G i))
    (R : ∀ i, Numbered (D i) (s i) (G i × G i))
    (hc : ∀ i, GammaHat (d i) (joint (p i) (sync (p i))))
    (hs : Num Γ s)
    (ha : Word Γ (fun i => Pullback.coset (R i).action (p i)))
    (hb : Word Γ (fun i => Pullback.coset (R i).action (sync (p i)))) :
    Word Γ (fun i => (child (p i) (R i) (hc i)).payload.encode) := by
  let q := fun i => sync (p i)
  exact Diagonal.request (G := fun i => joint (p i) (q i))
    (d := d) (m := s) (fun i => square (p i) (R i) (hc i))
    (fun i => left (p i) (q i)) (fun i => right (p i) (q i))
    hs (generated p q R hs ha hb)
    (ha.congr fun i => (on_left (p i) (q i) (R i)).symm)
    (hb.congr fun i => (on_right (p i) (q i) (R i)).symm)

section
variable {H : Type} [Group H] {k n m : ℕ}
    (p : GeneratorCoset (H × H)) (R : Numbered k m (H × H))
    (hc : GammaHat n (joint p (sync p)))

theorem promote_word (a : (child p R hc).Reply) :
    (promote p R hc a).map (GeneratorCoset.project R.action.range.subtype) =
      (child p R hc).numberedReply a := by
  refine Eq.trans ?_ ((square p R hc).recover_numbered a)
  unfold promote extend
  cases (square p R hc).recover a with
  | none => rfl
  | some c =>
    simp only [Option.map_some,GeneratorCoset.project,List.map_map,Function.comp_def]
    rfl

end

end GI.LogSquared.Wide.Wire
end
