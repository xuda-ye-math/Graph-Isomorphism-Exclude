module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Supported
public import GIMachine.Auxiliary.SingleExponential.Operators.Run
public import GIMachine.Quartic.Solvable.Selection.Cosets
public import GIMachine.First.Affine.Chart.Locate.Order

@[expose] public section

/-!
# Enumerating the stabilizer tails

Membership is ordinary permutation sifting on the concatenation of
the two supported lists. One bounded transversal is shared by all
pairs of centers, including pairs on different sides of a cut.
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

open GI.Position.Batches First.Affine.Chart

section

variable {α : Type} {Γ : Formula.Context α} {G : α → Type} [∀ i, Group (G i)]
    {s u : α → ℕ} {π : ∀ i, G i →* Perm (s i)}

theorem cosetMatches (inj : ∀ i, Function.Injective (π i))
    (K : ∀ i, Subgroup (G i)) (l : ∀ i, List (G i)) (hl : ∀ i, listGroup (l i) = K i)
    (hs : Num Γ s) (hg : PermList Γ (fun i => (l i).map (π i))) :
    Seed.Matches Γ (fun i => cosets (K i)) (fun _ => QuotientGroup.mk 1) π := by
  intro β Δ e r hr g h a b
  have n := hs.pull e r hr
  have c : Scan.Table Δ (fun i => π (e i) (g i * (h i)⁻¹)) :=
    Word.congr (a.mul (b.inv n) n) fun i => by simp only [map_mul,map_inv]
  apply (PermList.member (Word.pull hg e r hr) c n).congr
  intro i
  dsimp only
  rw [listGroup_map,Subgroup.mem_map_iff_mem (inj _),hl,cosets_iff]

theorem cap (a b : ℕ) (hb : Num Γ (fun i => 2 ^ s i)) (hn : Num Γ u) :
    Num Γ (fun i => (2 ^ (a*s i) * u i)^b) :=
  (Locate.power ((Locate.power hb a).mul hn) b).congr fun i => by rw [← pow_mul,Nat.mul_comm (s i)]

end

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Instance} {f : ∀ i, Frame Forest.history (q i)}
    {k : α → ℕ} {d : ∀ i, Forest.Display (f i) (Fin (k i))}
    {r : ∀ i, Finset (Fin (k i))}
    {H : ∀ i, Subgroup (f i).K} (l : ∀ i, List (H i)) (top : ∀ i, listGroup (l i) = ⊤)
variable (hs : Num Γ (fun i => (q i).degree))
    (hl : PermList Γ (fun i => (l i).map (labels (H i)))) (v : Domain Γ d r)
include hs hl v
variable (w : Domain Γ d (fun i => (r i)ᶜ)) {u : α → ℕ}
    (hu : ∀ i, (H i).index ≤ u i)
    (hb : Num Γ (fun i => 2 ^ (q i).degree)) (hn : Num Γ u)
include w top hb hn hu

theorem representatives :
    PermList Γ (fun i => (Centers.reps (d i) (H i) (l i) (top i) (r i) (u i)).map
      (labels (H i))) := by
  let _ : ∀ i, Finite (q i).G := fun i => (q i).D.finite
  let z := fun i => Centers.jointList (d i) (H i) (l i) (r i)
  have hz : PermList Γ (fun i => (z i).map (labels (H i))) :=
    Word.congr ((commutators l hs hl v).append (commutators l hs hl w))
      fun i => congrArg (Codec.permutation _).list.put List.map_append.symm
  have hm : Seed.Matches Γ (fun i => cosets (Centers.both (d i) (H i) (r i)))
      (fun _ => QuotientGroup.mk 1) (fun i => labels (H i)) :=
    cosetMatches (π := fun i => labels (H i)) (fun i => faithful (H i))
      (fun i => Centers.both (d i) (H i) (r i)) z
      (fun i => Centers.joint_eq (d i) (H i) (l i) (top i) (r i)) hs hz
  exact Solvable.Selection.tails_word _ _ l
    (fun i => (Centers.domain (H i)).member (z i))
    (fun i => Centers.both_test (d i) (H i) (l i) (top i) (r i))
    hs (cap 2 2 hb hn) hl (fun i => Centers.both_index (d i) (H i) (r i) (hu i)) hm

end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
