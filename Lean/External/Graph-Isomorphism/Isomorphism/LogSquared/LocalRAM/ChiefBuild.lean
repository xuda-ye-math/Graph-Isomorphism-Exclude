module

public import Isomorphism.LogSquared.LocalRAM.ChiefRecord

@[expose] public section

/-! # Initialization and the square bound on chief rounds -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

namespace Refinement

open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
open GI.RAM.First.Affine.Chart.Seed
open GI.LogSquared.Wide.BuildChain GI.ChiefStep
variable {α : Type} {Γ : Formula.Context α} (v : α → Atom.View)
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (B U : ∀ i, Level (v i))
    (hn : Num Γ (fun i => (v i).n))
    (hg : PermList Γ (fun i => (s i).map (v i).act))
    (hb : Given Γ v B) (hu : Given Γ v U)

open GI.Vector.Affine.Search
variable [∀ i, Finite (v i).G] {c : α → ℕ} (hc : Num Γ c)
    (bound : ∀ i, abelianOrder (v i).G ≤ c i)

include hn hg hc bound in
theorem build_word :
    Word Γ (fun i => tape (v i).act (BuildChain.build (v i).D (s i) (hs i)).chain) := by
  have rounds : Num Γ (fun i => Fintype.card (v i).X ^ 2) :=
    (hn.mul hn).congr fun i => by rw [(v i).size,pow_two]
  let base := fun i => Node.bot (v i).G (Fintype.card (v i).X)
  have empty : Given Γ v base := PermList.empty (fun i => (v i).n)
  have start : ∀ i, Nat.card (v i).G ≤ 2^(Fintype.card (v i).X ^ 2) *
      Nat.card (base i).group := by
    intro i
    have h := card_le_degree_pow (v i).D.ρ (v i).D.faithful
    rw [← pow_two,Nat.card_eq_fintype_card (α := (v i).X)] at h
    exact h.trans (Nat.le_mul_of_pos_right _ Nat.card_pos)
  exact run_word v s hs base hn hg empty hc bound rounds start

theorem tape_cast {G : Type} [Group G] [Finite G] {n : ℕ} (a : G →* Perm n) {b m : ℕ} (e : b = m)
    (q : BuildChain.Output (Node.bot G b) (b^2)) :
    tape a (Eq.mp (congrArg (fun j => BuildChain.Output (Node.bot G j) (j^2)) e) q).chain = tape a q.chain := by
  subst m
  rfl

end Refinement

end GI.LogSquared.Wide.Wire.TablesRun
end
