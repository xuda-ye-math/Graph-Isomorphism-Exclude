module

public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Movement
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Compressed stabilizers in a displayed auxiliary action

The second action need not be transitive, and the supplied list need not
generate the whole group. Taking a transporter from a point to itself
always returns its Schreier list.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation GI.Auxiliary.SingleExponential.Components.Covering
open GI.RAM.Auxiliary.SingleExponential.Components

private theorem found {G : Type} [Group G] {n : ℕ}
    (ρ : RightAction G (Fin n)) (l : List G) (j : Fin n) : (Movement.seek ρ l j j).isSome := by
  unfold Movement.seek
  cases h : (Sift.orbitReps ρ j l).find? (fun g => decide (ρ.act j g = j)) with
  | some => rfl
  | none =>
    exact False.elim (List.find?_eq_none.mp h 1 (Sift.orbitReps_one ρ j l)
      (decide_eq_true (ρ.act_one j)))

theorem fixList {α : Type} {Γ : Context α} {s n : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {π : ∀ i, G i →* Perm (s i)} {ρ : ∀ i, RightAction (G i) (Fin (n i))}
    (a : CoverRAM.Action Γ π ρ) (hi : ∀ i, Function.Injective (π i)) (hs : Num Γ s)
    (l : ∀ i, List (G i)) (labels : PermList Γ (fun i => (l i).map (π i)))
    (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => (compressGenerators (Sift.stabilizerList (ρ i) (j i) (l i))).map
      (π i)) := by
  let ps := fun i => (l i).map ((π i).prod (ρ i).toPerm)
  have hp : Scan.Batch Γ ps :=
    Direct.Extension.paired l (fun i => π i) (fun i => (ρ i).toPerm) hs a.count labels (a.list hs l labels)
  have header : Word Γ (fun i => Request.header (ps i)) :=
    hs.put.append (a.count.put.append hp)
  have ix := (hj.add (Num.const _ 1)).put
  have req : Word Γ (fun i => Align.request (ps i) (j i) (j i)) :=
    header.append (ix.append ix)
  let r := fun i => (Movement.seek (ρ i) (l i) (j i) (j i)).get (found (ρ i) (l i) (j i))
  let gens := fun i => Sift.stabilizerList (ρ i) (j i) (l i)
  have ans : Word Γ (fun i => Solvable.reply (π i) (some ⟨gens i, r i⟩)) := by
    apply (Align.transport_word (ps := ps) (i := j) (j := j) req).congr
    intro i
    have he : Align.onList (l i) (ρ i) (j i) (j i) = some ⟨gens i, r i⟩ := by
      change (Movement.seek (ρ i) (l i) (j i) (j i)).map _ = _
      conv => lhs; rw [← Option.some_get (found (ρ i) (l i) (j i))]
      rfl
    have h := Align.onList_project (l i) (ρ i) (j i) (j i) (π i)
    rw [he] at h
    exact congrArg (Payload.cosetCodec _).option.put h
  have raw : PermList Γ (fun i => (gens i).map (π i)) :=
    (Solvable.parts π (fun i => some ⟨gens i, r i⟩) hs ans).1
  exact Word.congr (raw.compressed hs) fun i => congrArg (Codec.permutation _).list.put
    (Window.compress_map (π i) (hi i) groupMember_spec groupMember_spec (gens i))

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
