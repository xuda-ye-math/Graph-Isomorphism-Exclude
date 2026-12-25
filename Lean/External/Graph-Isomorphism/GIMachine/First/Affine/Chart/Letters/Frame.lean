module

public import GIMachine.First.Atom.Probe.Tables
public import GIMachine.First.Image.Locate
public import GITheory.Table.Fixed.Alternating.Locate

@[expose] public section

/-!
# Visible data for a presented alternating quotient

The machine sees a faithful permutation action upstairs, generators for
the group and the kernel, and a lift of a single three-cycle. Every test
on the quotient can therefore use a membership test upstairs. Neither
the order nor a natural coordinate system is supplied to the program.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Letters

open Formula Image GI.Tables.Fixed.Recognition GI.Tables.Label

structure Frame where
  s : ℕ
  d : ℕ
  A : Type
  T : Type
  [grpA : Group A]
  [grpT : Group T]
  [eqT : DecidableEq T]
  p : Presentation s d A T
  hit : p.Hit

attribute [instance] Frame.grpA Frame.grpT Frame.eqT

namespace Frame

variable (F : Frame)

abbrev act := F.p.domain.ρ.toPerm
abbrev z := F.p.sample F.hit
abbrev π := F.p.project

def perm (u : MulAut F.T) : Equiv.Perm F.z.Index :=
  Decode.decode ((by decide : 7 ≤ 9).trans F.z.size.1)
    ((F.z.recognize.symm.trans u).trans F.z.recognize)

theorem same (g h : F.A) :
    F.act g * (F.act h)⁻¹ ∈ listGroup (F.p.low.map F.act) ↔ F.π g = F.π h := by
  rw [← map_inv, ← map_mul, listGroup_map, F.p.kernel,
    Subgroup.mem_map_iff_mem F.p.domain.faithful, MonoidHom.mem_ker, map_mul, map_inv,
    mul_inv_eq_one]

end Frame

variable {α β : Type} {Γ : Context α} {Δ : Context β} {F : α → Frame}

structure Ready (Γ : Context α) (F : α → Frame) : Prop where
  size : Num Γ (fun a => (F a).s)
  degree : Num Γ (fun a => (F a).d)
  gens : PermList Γ (fun a => (F a).p.gens.map (F a).act)
  low : PermList Γ (fun a => (F a).p.low.map (F a).act)
  hit : Scan.Table Γ (fun a => (F a).act (F a).hit.g)

abbrev Visible (Γ : Context α) (F : α → Frame) (g : ∀ a, (F a).A) :=
  Scan.Table Γ (fun a => (F a).act (g a))

namespace Ready

theorem pull (h : Ready Γ F) (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Ready Δ (fun z => F (e z)) :=
  ⟨h.size.pull e r hr, h.degree.pull e r hr, Word.pull h.gens e r hr,
    Word.pull h.low e r hr, Word.pull h.hit e r hr⟩

theorem liftFin (h : Ready Γ F) (n : α → ℕ) :
    Ready (Γ.bindFin n) (fun z => F z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

variable {g t : ∀ a, (F a).A}

theorem mul (h : Ready Γ F) (hg : Visible Γ F g) (ht : Visible Γ F t) :
    Visible Γ F (fun a => g a * t a) := by
  apply Word.congr (Scan.Table.mul hg ht h.size)
  intro a
  simp only [map_mul]

theorem inv (h : Ready Γ F) (hg : Visible Γ F g) :
    Visible Γ F (fun a => (g a)⁻¹) := by
  apply Word.congr (Scan.Table.inv hg h.size)
  intro a
  simp only [map_inv]

theorem same (h : Ready Γ F) (hg : Visible Γ F g) (ht : Visible Γ F t) :
    Num Γ (fun a => bit ((F a).π (g a) = (F a).π (t a))) := by
  apply (h.low.member (Scan.Table.mul hg (Scan.Table.inv ht h.size) h.size) h.size).congr
  intro a
  rw [(F a).same]

theorem commutes (h : Ready Γ F) (hg : Visible Γ F g) (ht : Visible Γ F t) :
    Num Γ (fun a => bit ((F a).π (g a) * (F a).π (t a) = (F a).π (t a) * (F a).π (g a))) := by
  apply (h.same (h.mul hg ht) (h.mul ht hg)).congr
  intro a
  rw [map_mul, map_mul]

theorem apart (h : Ready Γ F) (hg : Visible Γ F g) (ht : Visible Γ F t) :
    Num Γ (fun a => bit (Apart ((F a).π (g a)) ((F a).π (t a)))) := by
  apply (bit_and (h.commutes hg ht)
    (bit_and (bit_not (h.same hg ht)) (bit_not (h.same hg (h.inv ht))))).congr
  intro a
  rw [map_inv]
  rfl

end Ready

end GI.RAM.First.Affine.Chart.Letters
