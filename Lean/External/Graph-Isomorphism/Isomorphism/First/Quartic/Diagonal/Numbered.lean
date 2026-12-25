module

public import Isomorphism.First.Quartic.Diagonal.Square

@[expose] public section

/-!
# Compressing a numbered faithful child

The denominator list is empty. The other three lists are compressed
with the same membership tests and ordering as the abstract request.
-/

namespace GI.RAM.ShortRead.Diagonal

open Formula First GI.Faithful First.Image

def raw {G : Type} [Group G] {d m : ℕ} (R : Numbered d m G)
    (s t : GeneratorCoset G) : Payload :=
  ⟨m,R.gens.map R.action,[],s.project R.action,t.project R.action⟩

theorem compact_raw {G : Type} [Group G] {d m : ℕ} (R : Numbered d m G)
    (s t : GeneratorCoset G) :
    FourLists.compact (raw R s t) = (R.request s t).payload := by
  change Payload.mk m (compressGenerators (R.gens.map R.action),compressGenerators [],
    FourLists.coset (s.project R.action),FourLists.coset (t.project R.action)) = _
  rw [FourLists.compress,FourLists.pack,FourLists.pack]
  rfl

variable {α : Type} {Γ : Context α} {d m : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)]

theorem request (R : ∀ a, Numbered (d a) (m a) (G a))
    (s t : ∀ a, GeneratorCoset (G a))
    (hm : Num Γ m) (hg : PermList Γ (fun a => (R a).gens.map (R a).action))
    (hs : Word Γ (fun a => Pullback.coset (R a).action (s a)))
    (ht : Word Γ (fun a => Pullback.coset (R a).action (t a))) :
    Word Γ (fun a => ((R a).request (s a) (t a)).payload.encode) := by
  have h : Word Γ (fun a => (raw (R a) (s a) (t a)).encode) :=
    hm.put.append (Word.append hg (Word.append (PermList.empty m) (hs.append ht)))
  exact (FourLists.fields _ h).congr fun a => congrArg Payload.encode
    (compact_raw (R a) (s a) (t a))

theorem compose {G H : Type} [Group G] [Group H] {m : ℕ} (u : H →* Perm m)
    (f : G →* H) (s : GeneratorCoset G) :
    Pullback.coset (u.comp f) s = Pullback.coset u (s.project f) := by
  simp only [Pullback.coset,GeneratorCoset.project,List.map_map,Function.comp_def]
  rfl

end GI.RAM.ShortRead.Diagonal
