module

public import Isomorphism.First.Alternative.Short.Compress.Raw
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Exact compression of the four visible lists

The numerical membership test and the parent cover test agree on
every suffix of every input list. This preserves the actual chosen
permutations, their order and both representatives.
-/

noncomputable section

namespace GI.RAM.First.FourLists

open GI.Faithful

variable {n : ℕ}

def coset (a : GeneratorCoset (Perm n)) : GeneratorCoset (Perm n) :=
  ⟨compressGenerators a.generators,a.rep⟩

def compact (w : Payload) : Payload :=
  ⟨w.degree,compressGenerators w.data.1,compressGenerators w.data.2.1,
    coset w.data.2.2.1,coset w.data.2.2.2⟩

variable {G : Type} [Group G] {u : ℕ} (R : Numbered u n G)

theorem compress (s : List G) :
    compressGenerators (s.map R.action) =
      (compressWith R.member (s.map R.action.rangeRestrict)).map R.action.range.subtype := by
  have h := Window.compress_map _ R.action.range.subtype_injective R.member_spec groupMember_spec
    (s.map R.action.rangeRestrict)
  rw [List.map_map] at h
  exact h

theorem pack (a : GeneratorCoset G) :
    coset (a.project R.action) = (R.pack a).project R.cover.group.subtype := by
  change GeneratorCoset.mk (compressGenerators (a.generators.map R.action)) (R.action a.rep) = _
  rw [compress]
  rfl

theorem internal {d : ℕ} {H : Type} [Group H] (f : G →* H)
    (rels : List G) (hr : listGroup rels = f.ker) (hc : GammaHat d H)
    (a b : GeneratorCoset G) (ha : f.ker ≤ listGroup a.generators)
    (hb : f.ker ≤ listGroup b.generators) :
    compact ⟨n,R.gens.map R.action,rels.map R.action,a.project R.action,b.project R.action⟩ =
      (R.internal f rels hr hc a b ha hb).payload := by
  change Payload.mk n (compressGenerators (R.gens.map R.action),compressGenerators (rels.map R.action),
    coset (a.project R.action),coset (b.project R.action)) = _
  rw [compress,compress,pack,pack]
  rfl

end GI.RAM.First.FourLists

namespace GI.Faithful.Short

theorem raw_compressed {d : ℕ} (r : Short d) :
    RAM.First.FourLists.compact r.raw = r.internal.payload :=
  RAM.First.FourLists.internal r.numbered r.collapse r.relations r.relations_spec r.classBound
    r.left r.right r.left_full r.right_full

end GI.Faithful.Short
