module

public import Isomorphism.First.Alternative.Short.Pullback.Pick
public import Isomorphism.First.Alternative.Short.Compress.Read
public import GITheory.Bound.Intersection.Paired
public import GITheory.Bound.Intersection.WreathGenerators
public import GIMachine.First.Lift.Action

@[expose] public section

/-!
# Visible restricted pullback of a successful coset

The paired subgroup contributes all of its restricted kernel after
the lifted generators. The first coordinate of the resulting record
is then read directly from the front of each block permutation.
-/

namespace GI.RAM.ShortRead.Pullback

open Formula First GI.Faithful

def coset {G : Type} [Group G] {m : ℕ} (u : G →* Perm m) (b : GeneratorCoset G) : Bits :=
  (Payload.cosetCodec m).put (b.project u)

def reply {G : Type} [Group G] {m : ℕ} (u : G →* Perm m) (b : Option (GeneratorCoset G)) : Bits :=
  (Payload.cosetCodec m).option.put (b.map (GeneratorCoset.project u))

variable {α : Type} {Γ : Context α}
    {G H : α → Type} [∀ a, Group (G a)] [∀ a, Group (H a)]
    {m n : α → ℕ} (u : ∀ a, G a →* Perm (m a)) (v : ∀ a, H a →* Perm (n a))
    (hu : ∀ a, Function.Injective (u a)) (hv : ∀ a, Function.Injective (v a))
    (f : ∀ a, G a →* H a)

theorem parts (p : ∀ a, GeneratorCoset (G a)) (hm : Num Γ m)
    (hp : Word Γ (fun a => coset (u a) (p a))) :
    Image.PermList Γ (fun a => (p a).generators.map (u a)) ∧
    Scan.Table Γ (fun a => u a (p a).rep) :=
  FourLists.split_list hm (fun a => (p a).generators.map (u a))
    (fun a => (Codec.permutation (m a)).put (u a (p a).rep)) hp

theorem pull (p : ∀ a, GeneratorCoset (G a)) (b : ∀ a, GeneratorCoset (H a))
    (hm : Num Γ m) (hn : Num Γ n)
    (hp : Word Γ (fun a => coset (u a) (p a)))
    (hq : Word Γ (fun a => coset ((v a).comp (f a)) (p a)))
    (hb : Word Γ (fun a => coset (v a) (b a))) :
    Word Γ (fun a => coset (u a) ((Lifts.compute (u a) (v a) (hu a) (hv a)
      (f a) (p a).generators).pull (p a).rep (b a))) := by
  obtain ⟨hs,hx⟩ := parts u p hm hp
  obtain ⟨ht,hfx⟩ := parts (fun a => (v a).comp (f a)) p hn hq
  obtain ⟨hd,hy⟩ := parts v b hn hb
  let s := fun a => (p a).generators
  have hk := kernelList u v hu hv f s hm hn hs ht
  have hl := pickList u v hu hv f s hm hn hs ht (fun a => (b a).generators) hd
  have hr := representative u v hu hv f s hm hn hs ht (fun a => (p a).rep)
    (fun a => (b a).rep) hx hfx hy
  apply (Word.append (hl.append hk) hr).congr
  intro a
  simp only [coset,Payload.cosetCodec,Codec.pair,Codec.via,GeneratorCoset.project,
    Lifts.pull,List.map_append,List.map_map,Function.comp_def,s]

theorem first (p : ∀ a, GeneratorCoset (G a × G a)) (hm : Num Γ m)
    (hp : Word Γ (fun a => coset (Wreath.square (u a)) (p a))) :
    Word Γ (fun a => coset (u a) ((p a).project (MonoidHom.fst _ _))) := by
  obtain ⟨hs,hx⟩ := parts (fun a => Wreath.square (u a)) p (hm.add hm) hp
  let s := fun a => (p a).generators
  let z := fun a => ⇑(Wreath.square (u a))
  let t := fun a (g : G a × G a) => u a g.1
  have hl := Atom.Pointwise.left_list (m := m) s t z hm hm hs
    (fun a g => Lift.left (u a g.1,u a g.2))
  have hr := Atom.Pointwise.left_table (p := fun a => u a (p a).rep.1) (m := m) hm hx
    (fun a => Lift.left (u a (p a).rep.1,u a (p a).rep.2))
  apply (Word.append hl hr).congr
  intro a
  simp only [coset,Payload.cosetCodec,Codec.pair,Codec.via,GeneratorCoset.project,
    List.map_map,Function.comp_def,MonoidHom.coe_fst,s,t]

end GI.RAM.ShortRead.Pullback
