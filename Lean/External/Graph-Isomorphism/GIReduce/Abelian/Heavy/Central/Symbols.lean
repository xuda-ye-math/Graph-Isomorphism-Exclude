module

public import GIReduce.Abelian.Heavy.Central.Action

@[expose] public section

/-!
# A computable permutation action on simple quotient symbols

Each position is equipped with its intrinsic alphabet. A mark is a
position and a symbol in that alphabet. Its signal is the inverse image
of the symbol on the common cover of the accepted subgroup.
-/

namespace GI.Abelian.Heavy.Compute.Central.Board

open GI.Height.Compute GI.Service GI.Faithful.Rows Subgroup Function

variable {G X : Type} [Group G] [Fintype X] (F : Board G X)

def atomGens (i : F.Index) := F.gens.map (F.proj i)

theorem atom_generated (i : F.Index) : listGroup (F.atomGens i) = ⊤ := by
  rw [atomGens, listGroup_map, F.generated, Subgroup.map_top_of_surjective _ (F.factors.onto i)]

def alphabet (i : F.Index) : Alphabet (F.Atom i) :=
  Alphabet.compute _ (F.atom_generated i) (F.factors.item i).domain

abbrev Mark := Σ i : F.Index, (F.alphabet i).Index

def points : List F.Mark :=
  (List.finRange F.factors.maps.length).sigma fun i => List.finRange (F.alphabet i).points.length

theorem covers (p : F.Mark) : p ∈ F.points := by
  obtain ⟨i, j⟩ := p
  exact List.mem_sigma.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩

def signal (p : F.Mark) : Set F.W :=
  {w | F.proj p.1 w ∈ (F.alphabet p.1).points.get p.2}

theorem mark_eq {p q : F.Mark} (hi : p.1 = q.1) (he : F.signal p = F.signal q) : p = q := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  change i = j at hi
  subst j
  refine congrArg (Sigma.mk i) ((F.alphabet i).nodup.injective_get ?_)
  ext t
  obtain ⟨w, rfl⟩ := F.factors.onto i t
  exact Set.ext_iff.mp he w

variable [DecidableEq X] [DecidableEq G]

def shift (g : G) (p : F.Mark) : F.Mark :=
  ⟨F.move g p.1, (F.alphabet p.1).transport _ (F.iso g p.1) p.2⟩

theorem signal_shift (g : G) (p : F.Mark) (w : F.W) :
    MulAut.conjNormal g w ∈ F.signal (F.shift g p) ↔ w ∈ F.signal p := by
  let e := F.iso g p.1
  change F.proj (F.move g p.1) (MulAut.conjNormal g w) ∈
    (F.alphabet (F.move g p.1)).points.get ((F.alphabet p.1).transport _ e p.2) ↔ _
  rw [← F.iso_proj, Alphabet.transported]
  exact Finset.mem_map' e.toEquiv.toEmbedding

theorem shift_one (p : F.Mark) : F.shift 1 p = p := by
  apply F.mark_eq (F.move_one p.1)
  ext w
  simpa only [map_one, MulAut.one_apply] using F.signal_shift 1 p w

theorem shift_mul (g h : G) (p : F.Mark) : F.shift (g*h) p = F.shift g (F.shift h p) := by
  apply F.mark_eq (F.move_mul g h p.1)
  ext x
  obtain ⟨w, rfl⟩ := (MulAut.conjNormal (g*h) : MulAut F.W).surjective x
  rw [F.signal_shift, map_mul, MulAut.mul_apply, F.signal_shift, F.signal_shift]

def marked : G →* Equiv.Perm F.Mark :=
  MonoidHom.mk' (fun g => {
    toFun := F.shift g
    invFun := F.shift g⁻¹
    left_inv p := by rw [← F.shift_mul, inv_mul_cancel, F.shift_one]
    right_inv p := by rw [← F.shift_mul, mul_inv_cancel, F.shift_one]
  }) (fun g h => Equiv.ext (F.shift_mul g h))

theorem fixed_signal (g : G) (hm : F.marked g = 1) (p : F.Mark) (w : F.W) :
    MulAut.conjNormal g w ∈ F.signal p ↔ w ∈ F.signal p := by
  have he : F.shift g p = p := congrArg (fun u : Equiv.Perm _ => u p) hm
  have hk := F.signal_shift g p w
  rwa [he] at hk

end GI.Abelian.Heavy.Compute.Central.Board
