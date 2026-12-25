module

public import Isomorphism.First.Quartic.Ordinary.LayerPair.Fiber
public import GIMachine.First.Image.Membership

@[expose] public section

/-!
# Testing and compressing the fiber data

A pair whose relative displacement is outside the kernel is replaced
by the identity. Compression is performed after this test using the
faithful action on two copies. This also gives the exact register
contents on invalid replies.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Pair

noncomputable section

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {α : Type} {Γ : Formula.Context α} {x : α → Input}

open GI.RAM.ShortRead GI.Faithful.Layer

theorem coordinates (hx : Given Γ x)
    (w : ∀ i, GeneratorCoset ((x i).j.cover.group × (x i).j.cover.group))
    (hw : Word Γ (fun i => (x i).pair (w i))) :
    Scan.Batch Γ (fun i => (w i).generators.map (Rows.data (x i).j.cover.group.subtype)) ∧
    Scan.Record Γ (fun i => Rows.data (x i).j.cover.group.subtype (w i).rep) :=
  unpack hx.size hw

theorem difference (hx : Given Γ x) (g h : ∀ i, (x i).j.cover.group)
    (hg : Scan.Table Γ (fun i => (g i).val)) (hh : Scan.Table Γ (fun i => (h i).val)) :
    Scan.Table Γ (fun i => (g i * (h i)⁻¹).val) :=
  hg.mul (hh.inv hx.size) hx.size

theorem test (hx : Given Γ x) (s : ∀ i, List (x i).j.cover.group)
    (hs : PermList Γ (fun i => (s i).map (x i).j.cover.group.subtype))
    (g : ∀ i, (x i).j.cover.group) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Num Γ (fun i => bit ((x i).j.base.domain.member (s i) (g i))) := by
  apply (hs.member hg hx.size).congr
  intro i
  change bit ((x i).j.cover.group.subtype (g i) ∈ _) = _
  rw [listGroup_map,Subgroup.mem_map_iff_mem (x i).j.cover.group.subtype_injective]
  exact congrArg bit (propext ((x i).j.base.domain.member_iff (s i) (g i)).symm)

private theorem read_fit (a : Input) (p : a.j.cover.group × a.j.cover.group) :
    (if bit (a.F.fiberTest p) = 1 then
      (Codec.permutation (a.j.degree+a.j.degree)).put
        (Lift.block a.j.degree a.j.degree (Rows.data a.j.cover.group.subtype p))
    else (Codec.permutation (a.j.degree+a.j.degree)).put 1) =
      (Codec.permutation (a.j.degree+a.j.degree)).put (a.F.fiberAction (a.F.fit p)) := by
  simp only [bit_eq,Frame.fit]
  split
  · rfl
  · rw [map_one]

theorem fit_table (hx : Given Γ x) (hm : ∀ i, 0 < (x i).F.m)
    (p : ∀ i, (x i).j.cover.group × (x i).j.cover.group)
    (hp : Scan.Record Γ (fun i => Rows.data (x i).j.cover.group.subtype (p i))) :
    Scan.Table Γ (fun i => (x i).F.fiberAction ((x i).F.fit (p i))) := by
  have hd := difference hx (fun i => (p i).1) (fun i => (p i).2) hp.left hp.right
  have ht : Num Γ (fun i => bit ((x i).F.fiberTest (p i))) :=
    test hx (fun i => (x i).F.generators) (hx.kernel hm)
      (fun i => (p i).1 * (p i).2⁻¹) hd
  apply (Word.iteEq ht (Num.const Γ 1) (join hx.size hp)
    (Scan.Table.identity (hx.size.add hx.size))).congr
  exact fun i => read_fit (x i) (p i)

theorem fit_list (hx : Given Γ x) (hm : ∀ i, 0 < (x i).F.m)
    (l : ∀ i, List ((x i).j.cover.group × (x i).j.cover.group))
    (hl : Scan.Batch Γ (fun i => (l i).map (Rows.data (x i).j.cover.group.subtype))) :
    PermList Γ (fun i => ((l i).map (x i).F.fit).map (x i).F.fiberAction) := by
  let n := fun i => (l i).length
  have len : Num Γ n := hl.count.congr fun _ => List.length_map _
  let idx : ∀ z : Σ i, Fin (n i),
      Fin ((l z.1).map (Rows.data (x z.1).j.cover.group.subtype)).length :=
    fun z => ⟨z.2.val,by rw [List.length_map]; exact z.2.isLt⟩
  let hx' : Given (Γ.bindFin n) (fun z => x z.1) :=
    ⟨hx.degree.liftFin n,hx.measure.liftFin n,hx.frame.liftFin n⟩
  have read := (hl.liftFin n).get (hx.size.liftFin n) (hx.size.liftFin n)
    (i := idx) (Num.finIndex Γ n)
  simp only [List.get_eq_getElem,List.getElem_map,idx] at read
  simp_rw [List.map_map]
  exact Atom.Probe.mapTables (l := l) (fun i => (x i).F.fiberAction ∘ (x i).F.fit)
    len (fit_table hx' (fun z => hm z.1) (fun z => (l z.1).get z.2) read)

theorem fitCoset (hx : Given Γ x) (hm : ∀ i, 0 < (x i).F.m)
    (w : ∀ i, GeneratorCoset ((x i).j.cover.group × (x i).j.cover.group))
    (hw : Word Γ (fun i => (x i).pair (w i))) :
    Word Γ (fun i => Pullback.coset (x i).F.fiberAction ((x i).F.fitCoset (w i))) := by
  obtain ⟨g,r⟩ := coordinates hx w hw
  have hg := fit_list hx hm (fun i => (w i).generators) g
  have hr := fit_table hx hm (fun i => (w i).rep) r
  have h : PermList Γ (fun i =>
      ((x i).F.fitCoset (w i)).generators.map (x i).F.fiberAction) := by
    apply Word.congr (hg.compressed (hx.size.add hx.size))
    intro i
    exact congrArg (Codec.permutation _).list.put
      (Window.compress_map _ (x i).F.fiber_faithful
        (Tables.Fibers.member_spec (x i).F.numberedFiber) groupMember_spec _)
  exact Word.append h hr

theorem skipPairs (hx : Given Γ x) (hm : ∀ i, 0 < (x i).F.m)
    (w : ∀ i, GeneratorCoset ((x i).j.cover.group × (x i).j.cover.group))
    (hw : Word Γ (fun i => (x i).pair (w i))) :
    Word Γ (fun i => (x i).answer ((x i).F.skipPairs (w i))) :=
  (Word.bit Γ true).append (unpacked hx (fun i => (x i).F.fitCoset (w i))
    (fitCoset hx hm w hw))

end

end GI.Quartic.OrdinaryRAM.Regular.Layers.Pair
