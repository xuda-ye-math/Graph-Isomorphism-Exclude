module

public import GIE.Layers.Read
public import Isomorphism.LogSquared.CoreRAM.Block

@[expose] public section

/-! # The certificate builder is charged to the degree and the original input -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Records (Weighted)
open GI.LogSquared GI.LogSquared.QuotientChief
variable {e : α → Gap}

structure Certificate (q : Gap) where
  mark : Stamp q.R
  fixed : ∀ x ∈ q.P, mark.shift x mark.Z.toFinset = mark.Z.toFinset
  moved : ∃ x : q.R, mark.shift x mark.Z.toFinset ≠ mark.Z.toFinset

namespace Certificate

variable {q : Gap} (c : Certificate q)

theorem contains : listGroup q.theta ≤ c.mark.fixes := by
  rw [← q.P_map]
  rintro _ ⟨x,hx,rfl⟩
  exact (c.mark.mem x).mpr (c.fixed x hx)

theorem strict : c.mark.fixes < q.R := by
  obtain ⟨x,h⟩ := c.moved
  exact lt_of_le_not_ge c.mark.le fun e => h ((c.mark.mem x).mp (e x.property))

end Certificate

def payload (q : Gap) := pair ((Codec.permutation q.b).list.put q.theta)
  ((Codec.permutation q.b).list.put q.group)

def expanded (q : Gap) := CoreRAM.expanded q.b q.payload

def scale (q : Gap) := (Scales.mk q.b).P

structure Ready (Γ : Context α) (e : α → Gap) : Prop extends Given Γ e where
  budget : Num Γ (fun i => (e i).scale)

theorem unpack (w : Word Γ (fun i => (e i).expanded)) : Ready Γ e :=
  ⟨read (readNat w).2,(readNat w).1⟩

theorem Ready.write (w : Ready Γ e) : Word Γ (fun i => (e i).expanded) :=
  w.budget.put.append w.toGiven.write

theorem Ready.lift (w : Ready Γ e) (n : α → ℕ) :
    Ready (Γ.bindFin n) (fun z => e z.1) :=
  ⟨w.toGiven.lift n,w.budget.liftFin n⟩

def Plan (P : Gap → Prop) :=
  ∃ f : ∀ x : Subtype P, Certificate x.val,
    Transform (fun x : Subtype P => x.val.expanded) (fun x => description (f x).mark)

theorem provider (yes : Plan comm) (no : Plan (fun q => ¬q.comm)) : Nonempty Provider := by
  classical
  obtain ⟨f,hf⟩ := yes
  obtain ⟨g,hg⟩ := no
  let c (q : Gap) : Certificate q := if h : q.comm then f ⟨q,h⟩ else g ⟨q,h⟩
  let v (q : Gap) := description (c q).mark
  have choose : Transform expanded v := by
    intro α Γ e w
    apply cases_word (unpack (e := e) w).toGiven.comm_bit
    · let a := @Subtype.val α (fun i => (e i).comm)
      apply (hf (fun i => ⟨e (a i),i.property⟩) (w.reindex a)).congr
      intro i
      simp only [v,c,a,dite_eq_left i.property]
    · let a := @Subtype.val α (fun i => ¬(e i).comm)
      apply (hg (fun i => ⟨e (a i),i.property⟩) (w.reindex a)).congr
      intro i
      simp only [v,c,a,dite_eq_right i.property]
  refine ⟨⟨fun q => (c q).mark,fun q => (c q).contains,fun q => (c q).strict,?_⟩⟩
  obtain ⟨r,a,d,t⟩ := CoreRAM.compile Gap.b payload v choose
  refine ⟨r 0,a,d,?_⟩
  intro q s hs clean
  refine (t 0 q s hs clean.1 clean.2.1 clean.2.2).mono (LogSquaredBudget.mono ?_ (le_max_right _ _))
  change q.payload.length ≤ (Codec.nat.put q.b ++ q.payload).length
  rw [List.length_append]
  exact Nat.le_add_left _ _

end GIE.Descent.Gap
