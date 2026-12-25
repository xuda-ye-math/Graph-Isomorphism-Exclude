module

public import GIReduce.LogSquared.Positions.ListedDual
public import GIReduce.LogSquared.Positions.FixedScan
public import GITheory.LogSquared.Positions.MixedPrice
public import GIReduce.Position.Batches.Kernel

@[expose] public section

/-!
# Test all outside anchors before the reciprocal frame
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

variable {G X U I P : Type} [Group G] [Group U] [DecidableEq G] [DecidableEq X]
    [Fintype P] [DecidableEq P] (A : Named G I)
    [∀ i, Fintype (A.V i)] [∀ i, DecidableEq (A.V i)]
    [∀ i, Fintype (A.covectors i)] [∀ i, DecidableEq (A.covectors i)]
    (f : G →* Wreath U X) (R : GI.Service.Domain G P)
    (a : X → P) (ha : ∀ x, (slots f).idle x = R.ρ.stabilizer (a x))
    (xs : List X) (hx : ∀ x, x ∈ xs) (l : List G) (hl : listGroup l = ⊤)
    (B : A.Catalogue)

def cut (p : Finset X × A.Frame) :=
  inside (slots f) p.1 ⊓ A.test p.2

def cutList (p : Finset X × A.Frame) :=
  A.rowList R (A.listedDual B p.2) (insideList xs R.ρ a l R.points p.1)

include ha hx hl in
theorem cutList_eq (p : Finset X × A.Frame) :
    listGroup (cutList A R a xs l B p) = cut A f p := by
  rw [cutList,Named.rowList_eq,Named.listed_row,
    insideList_correct _ _ _ _ _ (slots f) ha hx R.faithful hl R.covers,cut]

def terminal (p : Finset X × A.Frame) :=
  Terminal.derive R (cut A f p) (cutList A R a xs l B p)
    (cutList_eq A f R a ha xs hx l hl B p)

theorem terminal_eq (p : Finset X × A.Frame) :
    listGroup (terminal A f R a ha xs hx l hl B p) = Terminal.last (cut A f p) (Fintype.card P^2) :=
  Terminal.derive_eq _ _ _ _

def schedule (r s : ℕ) :=
  (candidates xs (limit r s)) ×ˢ (B.frames (4*r))

omit [DecidableEq G] [∀ i, Fintype (A.V i)] [∀ i, DecidableEq (A.V i)]
    [∀ i, Fintype (A.covectors i)] [∀ i, DecidableEq (A.covectors i)] in
include hx in
theorem schedule_iff (r s : ℕ) (p : Finset X × A.Frame) :
    p ∈ schedule A xs B r s ↔ p.1.card ≤ limit r s ∧ A.length p.2 ≤ 4*r := by
  rcases p with ⟨t,z⟩
  rw [schedule,List.mem_product,candidates_iff _ _ hx,B.frames_iff]

end Mixed
end GI.LogSquared.Positions
end
