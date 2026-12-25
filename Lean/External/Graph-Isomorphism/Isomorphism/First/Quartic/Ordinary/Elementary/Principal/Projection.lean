module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Response
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Columns

@[expose] public section

/-!
# Projecting the two parts of a visible coset
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Response

open GI.RAM GI.RAM.Formula GI.Faithful GI.RAM.First GI.RAM.First.Image
open GI.RAM.ShortRead GI.Quartic.Large.Linear

variable {α : Type} {Γ : Formula.Context α} {G : α → Type} [∀ i, Group (G i)]
    {n k : α → ℕ} (f : ∀ i, G i →* Perm (n i))
variable {Q : α → Type} [∀ i, Group (Q i)] {m : α → ℕ}
    (v : ∀ i, Q i →* Perm (m i)) (hf : ∀ i, Function.Injective (f i))
    (s : ∀ i, List (G i)) (hs : ∀ i, listGroup (s i) = ⊤)
    (hn : Num Γ n) (hm : Num Γ m)
    (hu : PermList Γ (fun i => (s i).map (f i)))
    (φ : ∀ i, G i →* Q i)
    (ht : PermList Γ (fun i => (s i).map ((v i).comp (φ i))))
    (b : ∀ i, GI.Tables.Answer (G i))
    (hb : Word Γ (fun i => Jobs.response (f i) (b i)))

include hf hs hn hm hu ht hb

theorem projected :
    Word Γ (fun i => Jobs.response (v i) ((b i).map (GeneratorCoset.project (φ i)))) := by
  let c := fun i => (b i).getD ⟨[],1⟩
  let q := fun i => (v i).comp (φ i)
  obtain ⟨hl,hr⟩ := parts f b hn hb
  have hmem : ∀ i (g : G i), g ∈ listGroup (s i) :=
    fun i g => (hs i).symm ▸ Subgroup.mem_top g
  have he := GI.RAM.First.Quartic.Inflation.Affine.TopOnly.Columns.forwardList f q s hf hn hm hu ht
    (fun i => (c i).generators) (fun _ => id) hmem hl
  have hy := GI.RAM.First.Quartic.Inflation.Affine.TopOnly.Columns.forward f q s hf hn hm hu ht
    (fun i => (c i).rep) (fun i => hmem i _) hr
  apply (hb.iteTop ((Word.bit Γ true).append (Word.append he hy)) (Word.bit Γ false)).congr
  intro i
  dsimp only [c,q]
  cases b i with
  | none => rfl
  | some e =>
    simp only [Jobs.response,Option.map_some,GeneratorCoset.project,List.map_map]
    rfl

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Response

