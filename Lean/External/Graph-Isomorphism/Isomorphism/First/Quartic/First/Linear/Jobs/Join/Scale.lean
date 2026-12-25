module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Bounds
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Installed

@[expose] public section

/-!
# A single installed price for processing an attachment

The parent scale is already paid by the vector branch. Its degree bound
also controls the full table, so even a nonmonotone polynomial cost in
the attachment length can be given a common monomial price before the
degree or the invocation is specified.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Quartic.OrdinaryRAM

namespace Query

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {j : Internal d} {R : Frame j}

abbrev ofAttachment (z : GI.Faithful.Ordinary.Frame.Quartic.FullAttachment R t e) : Query := ⟨d,j,R,t,e,z⟩

theorem word_eq (z : GI.Faithful.Ordinary.Frame.Quartic.FullAttachment R t e) :
    (packetAt (hd := hd) (k := k) (.inr (.inr z))).word = (ofAttachment z).word := rfl

theorem fits {U : Installation t e hd k} (a : Invocation U) {N : ℕ} (hn : a.credit ≤ N)
    (z : GI.Faithful.Ordinary.Frame.Quartic.FullAttachment a.R t e) :
    Jobs.Transport.Fits (ofAttachment z).parent (N ^ Visible.vectorPower t e) :=
  Visible.recursive_fits a hn z.parent

theorem price {f : ℕ → ℕ} (hf : Poly f) :
    ∃ A b : ℕ, ∀ (u N : ℕ) (q : Query), 2 ≤ N → Jobs.Transport.Fits q.parent (N^u) →
      f q.word.length ≤ A * N^((u+1)*b) := by
  obtain ⟨C,r,run⟩ := hf
  have p : Poly (fun n => C * (n+1)^r) := ⟨C,r,fun _ => le_rfl⟩
  obtain ⟨A,b,pay⟩ := p.comp packet_poly
  refine ⟨A,b,?_⟩
  intro u N q hn h
  refine (run q.word.length).trans ((Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left (Nat.succ_le_succ (size h)) r)).trans ((pay (N^u)).trans ?_))
  rw [Nat.pow_mul,Nat.pow_succ]
  have pos : 0 < N^u := pow_pos (by omega) _
  have lower := Nat.mul_le_mul_left (N^u) hn
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end Query
end GI.Quartic.Large.Linear.Jobs.Join

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM.Formula GI.Quartic.OrdinaryRAM GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width)
open GI.Quartic.Model.Installed (localPlan)
open GI.Quartic.Large.Linear.Jobs

theorem attachment_cost {f : ℕ → ℕ} (hf : Poly f) :
    ∃ A b : ℕ, ∀ (main : GI.CFSG.Factors)
      (d : ℕ) (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ), a.credit ≤ N →
      ∀ z : GI.Faithful.Ordinary.Frame.Quartic.FullAttachment a.R (plan (localPlan base 0 0 d) 0) (width (localPlan base 0 0 d) 0),
        f (attachmentWord z).length ≤ A * N^b := by
  obtain ⟨A,b,pay⟩ := Join.Query.price hf
  let u := Visible.vectorPower (plan base 0) (width base 0)
  refine ⟨A,(u+1)*b,?_⟩
  intro main d hd a N hn z
  have h := Join.Query.fits a hn z
  rw [vectorPower_eq _ base _ 0] at h
  exact pay u N (Join.Query.ofAttachment z) (a.two hn) h

end GI.Quartic.Model.Reduced.Installed
