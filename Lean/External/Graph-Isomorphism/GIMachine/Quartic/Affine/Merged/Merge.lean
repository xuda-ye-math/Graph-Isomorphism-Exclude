module

public import GIMachine.Quartic.Affine.Merged.Images
public import GIMachine.Quartic.Affine.Nonprincipal.View
public import GIMachine.First.Listed.Merge.Word

@[expose] public section

/-!
# Collecting and reducing the translated replies

The raw stream contains one record per representative, counting failed
branches too. Its merge is followed by just one compression on the
original permutation domain.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Merged

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic

open GI.FiniteAlgebra.Dispatch (Result)
open GI.Vector.Affine.Frame (Images)

section

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m}

omit [DecidableEq P] in
theorem raw (view : Descent.View M u) (zs : List (Option (GeneratorCoset M.G))) :
    Listed.Merge.raw m (Codec.nat.put zs.length ++ zs.flatMap (Solvable.reply u)) =
      Solvable.reply u (GeneratorCoset.merge zs) := by
  let R : Numbered m m M.G :=
    { action := u
      injective := view.faithful
      gens := M.gens
      generated := M.generated
      classBound := GammaHat.of_injective u view.faithful (GammaHat.perm (by simp)) }
  have h := Listed.Merge.raw_eq R zs
  rw [Listed.Merge.stream_eq] at h
  exact h

variable (A : Images) (C : M.LetterCover) (v w : M.V)

theorem short {z} (hz : A.merged C v w = some z) :
    z.generators.length ≤ Nat.card P * Nat.card P := by
  unfold Images.merged Images.result at hz
  obtain ⟨t,_,rfl⟩ := Option.map_eq_some_iff.mp hz
  exact (Sift.fastCompress_correct M.π M.faithful M.points M.full t.generators).2

def translated (r : M.G) :=
  Result.shift C.H.subtype r (A.answer C v (M.action.act r⁻¹ w))

def replies := C.representatives.map (translated A C v w)

theorem ordered (view : Descent.View M u) :
    (GeneratorCoset.merge (replies A C v w)).map (fun z =>
      ⟨(Nonprincipal.view view).D.reduce z.generators,z.rep⟩) =
      A.merged C v w := by
  change _ = (GeneratorCoset.merge
    ((C.representatives.map (Result.collect C.H (A.branch C v w))).map Prod.fst)).map _
  rw [List.map_map]
  rfl

end

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {C : ∀ a, (M a).LetterCover} {b : α → ℕ}

theorem merge (A : Images) (view : ∀ a, Descent.View (M a) (u a)) (v w : ∀ a, (M a).V)
    (hm : Num Γ m) (hn : Num Γ (fun a => (C a).representatives.length))
    (hz : Word (Γ.bindFin fun a => (C a).representatives.length)
      (fun z => Solvable.reply (u z.1) (translated A (C z.1) (v z.1) (w z.1)
        ((C z.1).representatives.get z.2)))) :
    Word Γ (fun a => Solvable.reply (u a) (A.merged (C a) (v a) (w a))) := by
  let zs := fun a => replies A (C a) (v a) (w a)
  have h := Restrict.flatMap_word (l := fun a => (C a).representatives)
    (f := fun a r => Solvable.reply (u a) (translated A (C a) (v a) (w a) r)) hn hz
  have hstream : Word Γ (fun a => Codec.nat.put (zs a).length ++
      (zs a).flatMap (Solvable.reply (u a))) := by
    apply (hn.put.append h).congr
    intro a
    simp only [zs,replies,List.length_map,List.flatMap_map]
  have hr : Word Γ (fun a => Solvable.reply (Nonprincipal.view (view a)).act
      (GeneratorCoset.merge (zs a))) := by
    apply (Listed.Merge.raw_word hm hstream).congr
    intro a
    rw [Nonprincipal.view_act]
    exact raw (view a) (zs a)
  apply (Nonprincipal.shorten (fun a => Nonprincipal.view (view a))
    (fun a => GeneratorCoset.merge (zs a)) hm hr).congr
  intro a
  rw [Nonprincipal.view_act]
  exact congrArg (Solvable.reply (u a)) (ordered A (C a) (v a) (w a) (view a))

end GI.RAM.First.Quartic.Inflation.Affine.Merged
