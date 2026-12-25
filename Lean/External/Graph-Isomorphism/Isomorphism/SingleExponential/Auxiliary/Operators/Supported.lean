module

public import Isomorphism.SingleExponential.Auxiliary.Operators.DomainMask
public import Isomorphism.SingleExponential.Auxiliary.Operators.Send
public import Isomorphism.SingleExponential.Auxiliary.Forest.Narrow
public import GIReduce.Auxiliary.SingleExponential.Operators.Supported
public import GIMachine.First.Atom.Grow.Closure

@[expose] public section

/-!
# Computing the supported linear groups

The stabilizer generators are given in original coordinates. Extract
the pointwise stabilizer of the omitted letters, take its derived
group and read the resulting permutations in both domains.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module BasisRAM MulOpposite
open Recursion Adaptive TreeWire GI.Position.Equalizer

namespace Moving

section

variable {q : Instance} {f : Frame Forest.history q} (H : Subgroup f.K)

abbrev labels := (ordered f).comp H.subtype

abbrev view := ((ForestRAM.view q).restrict f.K).restrict H

theorem acts : (view H).act = labels H := by
  exact congrArg (fun u : q.G →* Perm q.degree => (u.comp f.K.subtype).comp H.subtype)
    (ForestRAM.view_act q)

theorem faithful : Function.Injective (labels H) :=
  (acts H) ▸ (view H).faithful

end

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Instance} {f : ∀ i, Frame Forest.history (q i)}
    {k : α → ℕ} {d : ∀ i, Forest.Display (f i) (Fin (k i))}
    {r : ∀ i, Finset (Fin (k i))}
    {H : ∀ i, Subgroup (f i).K} (l : ∀ i, List (H i)) (top : ∀ i, listGroup (l i) = ⊤)

theorem outside (hs : Num Γ (fun i => (q i).degree)) (v : Domain Γ d r) :
    Cover.Shown Γ (fun i => board (q i)) (fun i => ((d i).domain (r i))ᶜ) := by
  apply Cover.Shown.make hs
  let n := fun i => (q i).degree
  apply (bit_not (Cover.Shown.atSlot (Word.liftFin v n) Sigma.snd (Num.finIndex Γ n))).congr
  exact fun _ => congrArg bit (propext Finset.mem_compl.symm)

variable (hs : Num Γ (fun i => (q i).degree))
    (hl : PermList Γ (fun i => (l i).map (labels (H i)))) (v : Domain Γ d r)
include hs hl v

theorem supported :
    PermList Γ (fun i => (Centers.supported (d i) (H i) (l i) (r i)).map (labels (H i))) := by
  have h : PermList Γ (fun i => (l i).map (view (H i)).act) := by
    apply Word.congr hl
    intro i
    simp only [acts]
    rfl
  have t := Atom.Pointwise.fastPointwise (fun i => view (H i)) l
    (fun i => (q i).D.letters.inside ((d i).domain (r i))ᶜ)
    (fun i => (view (H i)).D.points) hs h (Cover.Shown.inside (outside hs v))
    (Atom.Pointwise.all_points _ hs)
  apply Word.congr t
  intro i
  simp only [acts]
  rfl

theorem commutators :
    PermList Γ (fun i => (Centers.commutators (d i) (H i) (l i) (r i)).map (labels (H i))) := by
  apply Word.congr (Atom.Grow.bracket_word hl (supported l hs hl v) hs)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Atom.Grow.bracket_map (Centers.domain (H i)) (labels (H i)) (faithful (H i))
      rfl (l i) (Centers.supported (d i) (H i) (l i) (r i))).symm

include top

theorem original :
    PermList Γ (fun i => (Centers.gens (d i) (H i) (l i) (top i) (r i)).map
      ((labels (H i)).comp (Centers.side (d i).parts (H i) (r i)).subtype)) := by
  apply Word.congr (commutators l hs hl v)
  intro i
  dsimp only
  rw [← Centers.gens_map (d i) (H i) (l i) (top i) (r i),List.map_map]
  rfl

theorem restricted :
    PermList Γ (fun i => (Centers.gens (d i) (H i) (l i) (top i) (r i)).map
      (numbered (Centers.action (d i) (H i) (r i)))) := by
  let g := fun i => Centers.gens (d i) (H i) (l i) (top i) (r i)
  let u := fun i => ⇑((labels (H i)).comp (Centers.side (d i).parts (H i) (r i)).subtype)
  let m := fun i => (g i).length
  have a := original l top hs hl v
  have b := Atom.Probe.entries (l := g) (f := u) a hs
  have t := Domain.smaller (d := fun z : Σ i, Fin (m i) => d z.1)
    (r := fun z => r z.1) (Word.liftFin v m)
    (fun z => Centers.embed (d z.1) (H z.1) (r z.1) ((g z.1).get z.2)) b
  apply Word.congr (Atom.Probe.mapTables (l := g)
    (fun i => Centers.action (d i) (H i) (r i)) (Atom.Probe.count (l := g) (f := u) a) t)
  exact fun _ => (Scalar.ordered _ _).symm

theorem convert :
    EqualizerRAM.Convert Γ (fun i => numbered (Centers.action (d i) (H i) (r i)))
      (fun i => (labels (H i)).comp (Centers.side (d i).parts (H i) (r i)).subtype) :=
  SelectionRAM.recode _ _
    (fun i => (Ordered.number (Positions.numbers _)).permCongrHom.injective.comp
      (Centers.faithful (d i) (H i) (r i)))
    (fun i => (faithful (H i)).comp (Centers.side (d i).parts (H i) (r i)).subtype_injective)
    (fun i => Centers.gens (d i) (H i) (l i) (top i) (r i))
    (fun i => Centers.gens_top (d i) (H i) (l i) (top i) (r i))
    (Domain.degree v) hs (restricted l top hs hl v) (original l top hs hl v)

end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
