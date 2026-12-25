module

public import GIReduce.Vector.Homogeneous.Enumeration.Nonprincipal
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Encoding
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Computing the existing nonprincipal packet at the enumeration price

Run the orbit search with the cap supplied by the simple-image proof.
The resulting list is the one consumed by the existing table. The
shift, compression and generator ordering use the original numbering.
All bounds are computed from the ordinary context.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra.Transport
open GI.RAM.Quartic

open GI.Enumeration GI.FiniteAlgebra
open GI.Vector.Homogeneous.Terminal.Nonprincipal

private theorem pack_enumeration {α : Type} {Γ : Context α} {m : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)] (f : ∀ a, G a →* Perm (m a))
    (l : ∀ a, List (G a)) (t : ∀ a, Option (G a))
    (hl : PermList Γ (fun a => (l a).map (f a)))
    (ht : PermList Γ (fun a => (t a).toList.map (f a))) :
    Word Γ (fun a => Solvable.reply (f a) ((t a).map fun g => ⟨l a,g⟩)) := by
  apply (Word.iteEq ht.count (Num.const Γ 0) (Word.bit Γ false)
    ((Word.bit Γ true).append (Word.append hl ht.data))).congr
  intro a
  dsimp only
  cases t a with
  | none => rfl
  | some g =>
    simp only [Option.toList_some,List.map_cons,List.map_nil,List.length_singleton,
      Nat.one_ne_zero,ite_false,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl

private theorem numbering_enumeration {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m}
    (v : Descent.View M u) (hg : GammaHat d M.G) (t : Tables.Input M.G) :
    TablePacket.display u M.gens t = t.packet (M.available hg) := by
  have he := v.size
  subst m
  rw [← v.numbered_eq]
  rfl

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x)

variable (hs : ∀ a, (M a).action.Simple)
    (ho : ∀ a, ¬ Principal (M a).action (x a).f)
    (main : GI.CFSG.Factors) (hw : Num Γ (fun a => workScale (d a)))
variable (i j : ∀ a, (w a).Row) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val))

include h hx main hw hi hj

theorem enumerationRaw :
    Word Γ (fun a => Solvable.reply
      ((u a).comp ((w a).labels.stabilizer ((w a).index.symm (i a))).subtype)
      (((w a).directRow (hs a) (ho a) ((w a).index.symm (i a))).raw ((w a).index.symm (j a)))) := by
  let r := fun a => (w a).index.symm (i a)
  let c := fun a => (w a).index.symm (j a)
  let G := fun a => (w a).labels.stabilizer (r a)
  let X := fun a => (w a).system.Component (r a)
  let ρ := fun a => (w a).localAction (r a)
  let f := fun a => (u a).comp (G a).subtype
  let s := fun a => (w a).localGens (r a)
  let L := fun a => ((w a).directRow (hs a) (ho a) (r a)).words
  let v : ∀ a, X a := fun _ => 0
  let t := fun a => (w a).aim (r a) (c a)
  let _ : ∀ a, DecidableEq (X a) := fun a => (w a).componentEq (r a)
  have hg := h.rowLocal i hi
  have z := Nonprincipal.Direct.read (Γ := Γ) (G := fun a => ↥(G a)) (X := X)
    (ρ := ρ) (v := v) (t := t) (f := f) (k := f) s L h.degree h.degree (Cap.fixed_power hw 20282) hg hg
    (h.rowSourceTest hx i hi) (h.rowTargetTest hx i j hi hj)
    (fun a => (w a).enumeration_row (r a) main (hs a) (ho a))
  exact pack_enumeration f (fun a => Sift.schreierList (ρ a) (v a) (s a) (L a))
    (fun a => (L a).find? (fun g => decide ((ρ a).act (v a) g = t a))) z.1 z.2

theorem enumerationCell :
    Word Γ (fun a => Solvable.reply (u a)
      ((Rows.build (w a) (hs a) (ho a)).entry (i a) (j a))) := by
  let r := fun a => (w a).index.symm (i a)
  let c := fun a => (w a).index.symm (j a)
  let f := fun a => ((w a).labels.stabilizer (r a)).subtype
  let t := fun a => (w a).send (r a) (c a)
  let z := fun a => ((w a).directRow (hs a) (ho a) (r a)).raw (c a)
  let y := fun a => Dispatch.Result.shift (f a) (t a) (z a)
  let v := fun a => Nonprincipal.view (h.view a).some
  have hv (a) : (v a).act = u a := Nonprincipal.view_act (h.view a).some
  have h₁ := Solvable.shift (G := fun a => (M a).G)
    (H := fun a => (w a).labels.stabilizer (r a)) u f t z
    h.degree (h.rowSend i j hi hj) (h.enumerationRaw hx hs ho main hw i j hi hj)
  have h₂ : Word Γ (fun a => Solvable.reply (v a).act (y a)) :=
    h₁.congr (fun a => by rw [hv])
  apply (Nonprincipal.shorten v y h.degree h₂).congr
  intro a
  rw [hv,Rows.entry_eq]
  rfl

variable (hg : ∀ a, GammaHat (d a) (M a).G)

omit hi hj in
theorem enumerationPacket :
    Word Γ (fun a =>
      ((Rows.build (w a) (hs a) (ho a)).table.packet ((M a).available (hg a))).encode) := by
  let t := fun a => (Rows.build (w a) (hs a) (ho a)).table
  have ht : Word Γ (fun a => (TablePacket.display (u a) (M a).gens (t a)).encode) := by
    refine TablePacket.assemble u (fun a => (M a).gens) t h.degree h.rows h.perms
      h.outerGenerators ?_
    intro β Δ e r he i j hi hj
    exact (h.pull e r he).enumerationCell (hx.pull e r he) (fun z => hs (e z)) (fun z => ho (e z))
      main (hw.pull e r he) i j hi hj
  exact ht.congr fun a => congrArg Tables.Packet.encode (numbering_enumeration (h.view a).some (hg a) (t a))

omit hi hj in
theorem enumerationMeasure :
    Num Γ (fun a => (Rows.build (w a) (hs a) (ho a)).table.measure ((M a).available (hg a))) :=
  (Num.const Γ 16).add (h.enumerationPacket hx hs ho main hw hg).length

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Seed
