module

public import Isomorphism.Quartic.Affine.Induced.Interface
public import GIMachine.First.Labels.Transform
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# Preparing and reading a short constraint

The short question contains the image of the whole cover and the
supplied coset. In the empty case an empty generator list and identity
are the default data. The decoder retains the original presence bit.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic.Aligned.Common

theorem projected_id {G : Type} [Group G] (b : GeneratorCoset G) :
    b.project (MonoidHom.id _) = b := by
  cases b
  simp [GeneratorCoset.project]

theorem tag_eq {n : ℕ} (a : Option (GeneratorCoset (Perm n))) :
    Meet.tag a = Solvable.reply (MonoidHom.id _) a := by
  cases a <;> simp only [Meet.tag,Solvable.reply,Option.map_none,Option.map_some,projected_id]

def defaultCoset {G : Type} [Group G] (y : Option (GeneratorCoset G)) : GeneratorCoset G :=
  ⟨Solvable.generators y,Solvable.representative y⟩

theorem default_some {G : Type} [Group G] (b : GeneratorCoset G) :
    defaultCoset (some b) = b := rfl

variable {α : Type} {Γ : Context α} {b : ℕ}

theorem tag_data {n : α → ℕ} (q : ∀ a, Option (GeneratorCoset (Perm (n a))))
    (hn : Num Γ n) (hq : Word Γ (fun a => Meet.tag (q a))) :
    Num Γ (fun a => bit (q a = none)) ∧
      Word Γ (fun a => (Payload.cosetCodec (n a)).put (defaultCoset (q a))) := by
  let f := fun a => MonoidHom.id (Perm (n a))
  have hh := hq.congr fun a => tag_eq (q a)
  obtain ⟨hs,ht⟩ := Solvable.parts f q hn hh
  refine ⟨Solvable.absent f q hh,?_⟩
  apply Word.congr (Word.append hs ht)
  intro a
  change (Payload.cosetCodec (n a)).put ((defaultCoset (q a)).project (MonoidHom.id _)) = _
  rw [projected_id]

namespace Pull

variable (z : Pull b)

def source := z.M.image z.f

def target := defaultCoset z.allowed

def question := Codec.nat.put z.n ++
  ((Payload.cosetCodec z.n).put z.source ++ (Payload.cosetCodec z.n).put z.target)

def answer (E : Short.Engine) := (Short.run z.source z.target E).1

end Pull

structure Known (Γ : Context α) (z : α → Pull b) : Prop where
  degree : Num Γ (fun a => (z a).m)
  width : Num Γ (fun a => (z a).n)
  gens : PermList Γ (fun a => (z a).M.gens.map (z a).u)
  actions : PermList Γ (fun a => (z a).M.gens.map (z a).f)
  allowed : Word Γ (fun a => Meet.tag (z a).allowed)

namespace Known

variable {z : α → Pull b}

theorem read (h : Word Γ (fun a => (z a).input)) : Known Γ z := by
  unfold Pull.input at h
  obtain ⟨hm,w⟩ := Labels.readNat h
  obtain ⟨hn,w⟩ := Labels.readNat w
  obtain ⟨hg,w⟩ := Fields.split w
  obtain ⟨ht,hc⟩ := Fields.split w
  exact ⟨hm,hn,hg,ht,hc⟩

theorem write (h : Known Γ z) : Word Γ (fun a => (z a).input) :=
  h.degree.put.append (h.width.put.append ((Fields.frame_word h.gens).append
    ((Fields.frame_word h.actions).append h.allowed)))

theorem source (h : Known Γ z) :
    Word Γ (fun a => (Payload.cosetCodec (z a).n).put (z a).source) := by
  apply Word.congr (Word.append h.actions (Scan.Table.identity h.width))
  intro a
  simp only [Pull.source,Frame.image, Frame.all,GeneratorCoset.project,map_one]
  rfl

theorem ask (h : Known Γ z) : Word Γ (fun a => (z a).question) :=
  h.width.put.append (h.source.append (tag_data _ h.width h.allowed).2)

end Known
end GI.RAM.First.Quartic.Inflation.Affine.Induced
