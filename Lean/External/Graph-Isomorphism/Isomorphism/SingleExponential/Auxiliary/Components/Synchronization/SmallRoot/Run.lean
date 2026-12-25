module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Stages

@[expose] public section

/-!
# Running the two list tests

The three bits are observable: success on the blocks, vanishing of the
radical on the blocks, and success at the centers. Only the branch in which
both tests succeed is completed here.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

variable {c C : ℕ}

namespace Part
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

/-- A procedure for a failed test on the blocks. -/
abbrev BlockFailed (T : SideList) (c C : ℕ) :=
  ∀ {w : Site} {r : Hand} (x : RadicalCase C w r), ¬x.BlockPass T → Reduction.Result x.a c

/-- A procedure for blocks whose algebras are semisimple. -/
abbrev BlockSemisimple (T : SideList) (c C : ℕ) :=
  ∀ {w : Site} {r : Hand} (x : RadicalCase C w r) (s : x.BlockPass T), x.BlockSimple s →
    Reduction.Result x.a c

/-- A procedure for a failed test at the centers. -/
abbrev CenterFailed (T : SideList) (c C : ℕ) :=
  ∀ {w : Site} {r : Hand} (x : RadicalCase C w r) (s : x.BlockPass T)
    (z : ¬x.BlockSimple s), ¬x.CenterPass s z → Reduction.Result x.a c

variable {T : SideList}

def BlockFailed.Renders (k : BlockFailed T c C) : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {f : entries.Steps c} {r : Hand}
      (x : ∀ i, RadicalCase C (w i) r) (n : ∀ i, ¬(x i).BlockPass T),
    RadicalCase.Shown f Γ x →
    Reduction.Delivered f Γ w (fun i => (x i).a) (fun i => k (x i) (n i))

def BlockSemisimple.Renders (k : BlockSemisimple T c C) : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {f : entries.Steps c} {r : Hand}
      (x : ∀ i, RadicalCase C (w i) r) (s : ∀ i, (x i).BlockPass T)
      (z : ∀ i, (x i).BlockSimple (s i)),
    RadicalCase.Shown f Γ x →
    Reduction.Delivered f Γ w (fun i => (x i).a) (fun i => k (x i) (s i) (z i))

def CenterFailed.Renders (k : CenterFailed T c C) : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {f : entries.Steps c} {r : Hand}
      (x : ∀ i, RadicalCase C (w i) r) (s : ∀ i, (x i).BlockPass T)
      (z : ∀ i, ¬(x i).BlockSimple (s i)) (n : ∀ i, ¬(x i).CenterPass (s i) (z i)),
    RadicalCase.Shown f Γ x →
    Reduction.Delivered f Γ w (fun i => (x i).a) (fun i => k (x i) (s i) (z i) (n i))

namespace RadicalCase

variable (k₁ : BlockFailed T c C) (k₂ : BlockSemisimple T c C) (k₃ : CenterFailed T c C)

section

variable {w : Site} {r : Hand} (x : RadicalCase C w r)

open scoped Classical in
/-- The second test, at the centers. -/
def atCenters (s : x.BlockPass T) (z : ¬x.BlockSimple s) : Reduction.Result x.a c :=
  if t : x.CenterPass s z then x.a.success (x.final s z t) (x.final_successful s z t)
  else k₃ x s z t

open scoped Classical in
/-- The dispatch on the radical of the algebras on the blocks. -/
def onBlocks (s : x.BlockPass T) : Reduction.Result x.a c :=
  if z : x.BlockSimple s then k₂ x s z else x.atCenters k₃ s z

open scoped Classical in
/-- The two list tests. -/
def run : Reduction.Result x.a c :=
  if s : x.BlockPass T then x.onBlocks k₂ k₃ s else k₁ x s

end

variable {α : Type} {Γ : Context α} {w : α → Site} {f : entries.Steps c} {r : Hand}
    {x : ∀ i, RadicalCase C (w i) r}

theorem Shown.reindex (h : Shown f Γ x) {β : Type} (g : β → α) :
    Shown f (Γ.reindex g) (fun i => x (g i)) :=
  ⟨h.input.reindex g, h.root.reindex g,
    h.deck.weaken (e := g) (Δ := Γ.reindex g) ⟨id,fun _ _ => rfl⟩, h.child.reindex g,
    h.proj.reindex g⟩

variable (hT : T.Renders) (h : Shown f Γ x)
include hT h

omit hT in
theorem relaxedListed : Listed Γ (fun i => (x i).a.q) r (fun i => (x i).relaxed) :=
  GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.listedRadical h.child (fun i => (x i).hr)

theorem blocksDisplay :
    CoverRAM.Display Γ (fun i => (x i).a.q.u) (fun i => (x i).blocks T) :=
  GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.blockDeckDisplay (relaxedListed h) _
    (hT (fun i => (x i).a) (fun i => (x i).S.child) h.input h.child)

theorem blockBit : Num Γ (fun i => bit ((x i).BlockPass T)) :=
  Synchronization.Tree.deckLevelSuccessfulBit (relaxedListed h) (blocksDisplay hT h)
    (fun i => (x i).blocks_le T)

variable (s : ∀ i, (x i).BlockPass T)

theorem joinedListed : Listed Γ (fun i => (x i).a.q) r (fun i => (x i).joined (s i)) :=
  Synchronization.Tree.listedLiftDemandDet (relaxedListed h) (blocksDisplay hT h)
    (fun i => (x i).blocks_le T) s

theorem simpleBit : Num Γ (fun i => bit ((x i).BlockSimple (s i))) :=
  GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.firstJacobsonBot (joinedListed hT h s)

variable (z : ∀ i, ¬(x i).BlockSimple (s i))

theorem againListed : Listed Γ (fun i => (x i).a.q) r (fun i => (x i).again (s i) (z i)) :=
  GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.listedRadical (joinedListed hT h s) z

theorem centerBit : Num Γ (fun i => bit ((x i).CenterPass (s i) (z i))) :=
  Synchronization.Tree.deckLevelSuccessfulBit (againListed hT h s z)
    (GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.centerDeckDisplay (againListed hT h s z)) (fun _ => le_rfl)

theorem finalListed (t : ∀ i, (x i).CenterPass (s i) (z i)) :
    Listed Γ (fun i => (x i).a.q) r (fun i => (x i).final (s i) (z i) (t i)) :=
  Synchronization.Tree.listedLiftDemandDet (againListed hT h s z)
    (GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.centerDeckDisplay (againListed hT h s z)) (fun _ => le_rfl) t

omit hT h s z in
/-- The physical replay of the second test. -/
theorem atCentered (hT : T.Renders) (h₃ : k₃.Renders) (h : Shown f Γ x)
    (s : ∀ i, (x i).BlockPass T) (z : ∀ i, ¬(x i).BlockSimple (s i)) :
    Reduction.Delivered f Γ w (fun i => (x i).a)
      (fun i => (x i).atCenters k₃ (s i) (z i)) := by
  apply Reduction.Delivered.branch (fun i => (x i).CenterPass (s i) (z i)) (centerBit hT h s z)
  · let g := @Subtype.val α fun i => (x i).CenterPass (s i) (z i)
    apply (succeeded (finalListed hT (h.reindex g) (fun i => s (g i)) (fun i => z (g i))
      (fun i => i.property))
      (fun i => (x (g i)).final_successful (s (g i)) (z (g i)) i.property)).congr
    intro i
    unfold atCenters
    rw [dite_eq_left i.property]
  · let g := @Subtype.val α fun i => ¬(x i).CenterPass (s i) (z i)
    apply (h₃ (fun i => x (g i)) (fun i => s (g i)) (fun i => z (g i)) (fun i => i.property)
      (h.reindex g)).congr
    intro i
    unfold atCenters
    rw [dite_eq_right i.property]

omit hT h s z in
/-- The physical replay of the dispatch on the blocks. -/
theorem onBlocked (hT : T.Renders) (h₂ : k₂.Renders) (h₃ : k₃.Renders) (h : Shown f Γ x)
    (s : ∀ i, (x i).BlockPass T) :
    Reduction.Delivered f Γ w (fun i => (x i).a) (fun i => (x i).onBlocks k₂ k₃ (s i)) := by
  apply Reduction.Delivered.branch (fun i => (x i).BlockSimple (s i)) (simpleBit hT h s)
  · let g := @Subtype.val α fun i => (x i).BlockSimple (s i)
    apply (h₂ (fun i => x (g i)) (fun i => s (g i)) (fun i => i.property) (h.reindex g)).congr
    intro i
    unfold onBlocks
    rw [dite_eq_left i.property]
  · let g := @Subtype.val α fun i => ¬(x i).BlockSimple (s i)
    apply (atCentered k₃ hT h₃ (h.reindex g) (fun i => s (g i)) (fun i => i.property)).congr
    intro i
    unfold onBlocks
    rw [dite_eq_right i.property]

omit hT h s z in
/-- The physical replay of the two list tests. -/
theorem ran (hT : T.Renders) (h₁ : k₁.Renders) (h₂ : k₂.Renders) (h₃ : k₃.Renders)
    (h : Shown f Γ x) :
    Reduction.Delivered f Γ w (fun i => (x i).a) (fun i => (x i).run k₁ k₂ k₃) := by
  apply Reduction.Delivered.branch (fun i => (x i).BlockPass T) (blockBit hT h)
  · let g := @Subtype.val α fun i => (x i).BlockPass T
    apply (onBlocked k₂ k₃ hT h₂ h₃ (h.reindex g) (fun i => i.property)).congr
    intro i
    unfold run
    rw [dite_eq_left i.property]
  · let g := @Subtype.val α fun i => ¬(x i).BlockPass T
    apply (h₁ (fun i => x (g i)) (fun i => i.property) (h.reindex g)).congr
    intro i
    unfold run
    rw [dite_eq_right i.property]

end RadicalCase

/-- The procedure for children with nonzero radical, from the three remaining outcomes. -/
def SmallRadical.staged (k₁ : BlockFailed T c C) (k₂ : BlockSemisimple T c C)
    (k₃ : CenterFailed T c C) : SmallRadical c C :=
  fun d a h _ A lin b S n hr => RadicalCase.run k₁ k₂ k₃ ⟨d,a,h,A,lin,b,S,n,hr⟩

theorem SmallRadical.staged_renders {k₁ : BlockFailed T c C} {k₂ : BlockSemisimple T c C}
    {k₃ : CenterFailed T c C} (hT : T.Renders) (h₁ : k₁.Renders) (h₂ : k₂.Renders)
    (h₃ : k₃.Renders) : SmallRadical.Renders (SmallRadical.staged k₁ k₂ k₃) := by
  intro α Γ w d f a h r A lin b S n hr v u D B P
  exact RadicalCase.ran k₁ k₂ k₃ hT h₁ h₂ h₃
    (x := fun i => ⟨d i,a i,h i,A i,lin i,b i,S i,n i,hr i⟩) ⟨v,u,D,B,P⟩

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
