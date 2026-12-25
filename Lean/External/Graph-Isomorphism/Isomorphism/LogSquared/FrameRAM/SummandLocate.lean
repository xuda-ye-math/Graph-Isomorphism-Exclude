module

public import Isomorphism.LogSquared.FrameRAM.SummandAccess

@[expose] public section

/-! # Moving between the original action and the simple quotient tables -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Access
variable {p : α → Plan} {j : ∀ i, (p i).I} (h : Access Γ p j)
include h

theorem weaker {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Access Δ (fun i => p (e i)) (fun i => j (e i)) :=
  by
    have a := Word.pull h.lifts e inc.port inc.value
    have b := Word.pull h.kernel e inc.port inc.value
    exact ⟨h.degree.weaken inc,a,b⟩

theorem extend (n : α → ℕ) : Access (Γ.bindFin n) (fun i => p i.1) (fun i => j i.1) :=
  ⟨h.degree.liftFin n,PermList.liftFin h.lifts n,PermList.liftFin h.kernel n⟩

theorem count : Num Γ (fun i => ((p i).display (j i)).n) :=
  h.lifts.count.congr fun _ => (List.length_map _).trans (List.length_map _).symm

theorem entry (k : ∀ i, Fin ((p i).display (j i)).n) (hk : Num Γ (fun i => (k i).val)) :
    Scan.Table Γ (fun i => (p i).v.act ((p i).entry (j i) (k i))) :=
  Atom.Probe.get (f := fun i => (p i).v.act) (l := fun i => (p i).lifts (j i))
    h.lifts h.degree (i := fun i => (k i).cast (List.length_map ((p i).projection (j i)))) hk

variable {x y : ∀ i, (p i).v.G}

theorem same (hx : Scan.Table Γ (fun i => (p i).v.act (x i)))
    (hy : Scan.Table Γ (fun i => (p i).v.act (y i))) :
    Num Γ (fun i => bit ((p i).projection (j i) (x i) = (p i).projection (j i) (y i))) := by
  apply (PermList.member h.kernel (hx.mul (hy.inv h.degree) h.degree) h.degree).congr
  intro i
  apply congrArg bit
  apply propext
  rw [← map_inv,← map_mul,listGroup_map,mem_map_iff_mem (p i).v.faithful,
    Plan.ideal_eq,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]

theorem locate (hx : Scan.Table Γ (fun i => (p i).v.act (x i))) :
    Num Γ (fun i => (((p i).display (j i)).rank ((p i).projection (j i) (x i))).val) := by
  let n := fun i => ((p i).display (j i)).n
  let f := fun i => (p i).projection (j i)
  let r := fun i => ((p i).display (j i)).rank
  let he := h.extend n
  exact firstFin (p := fun i k => f i ((p i).entry (j i) k) = f i (x i)) h.count
    (he.same (x := fun z => (p z.1).entry (j z.1) z.2) (y := fun z => x z.1)
      (he.entry (fun z => z.2) (Num.finIndex _ _)) (hx.liftFin n))
    (fun i => r i (f i (x i))) (fun i => (p i).section_eq (j i) _)
    (fun i k lt eq => lt.ne (congrArg Fin.val (((p i).rank_entry (j i) k).symm.trans
      (congrArg (r i) eq))))

end Access

end Summand

end Node

end GI.LogSquared.FrameRAM
end
