module

public import GIE.Parameters.Attempt
public import GIE.Integration.Sharp

@[expose] public section

/-! # Testing precedes the charged group routine, even on rejection -/

noncomputable section
namespace GIE.Parameters

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Wire GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Labels GIE.Closure GIE.Boundary GIE.Pieces

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.LogSquared.Feedback GIE.Trees GIE.Anchors
open scoped Classical

variable {b t k s : α → ℕ} {f : α → Groups.Input}

namespace Attempt

theorem test : Condition expanded ok := by
  intro α Γ f w
  obtain ⟨h,l,r⟩ := parse (g := f) w
  exact successful_test h.data h.degree h.width h.length l r

def request (q : Subtype ok) := q.val.packet q.property

theorem send : Transform (fun q : Subtype ok => q.val.expanded) (fun q => (request q).input) := by
  intro α Γ f w
  obtain ⟨h,l,r⟩ := parse (g := fun i => (f i).val) w
  have a : Groups.Side.Given Γ (fun i => (request (f i)).X) :=
    ⟨⟨h.width,h.degree,h.length,l⟩,h.data.r,h.data.A⟩
  have b : Groups.Side.Given Γ (fun i => (request (f i)).Y) :=
    ⟨⟨h.width,h.degree,h.length,r⟩,h.data.s,h.data.B⟩
  exact writePair a.write b.write

/-- A rejected attempt makes no list call. Otherwise the maximum is
taken over the calls made in both stabilizer chains and the cross test. -/
def profile {l : ℕ} (L : Port) (R : CoprimeSolver) (S : Backend.Tables l)
    (q : Attempt) :=
  if e : q.ok then Groups.Packet.batches L R S (q.packet e) else 0

theorem using_lists {l : ℕ} (L : Port) (R : CoprimeSolver) (S : Backend.Tables l)
    (D : Schedule L) (h : SubsetProgram 20 R) (j : ℕ) :
    Routine j (fun q => D.cost q.t q.b (profile L R S q)) expanded output := by
  apply Routine.branch ok test
  · have w := ((Groups.Packet.run_with (c := j) L R S D h).pull request).pre
      (x := fun q : Subtype ok => q.val.expanded) send
    have e : ∀ i : Subtype ok, Groups.Packet.measured L R S D (request i) ≤
        D.cost i.val.t i.val.b (profile L R S i.val) := by
      intro i
      rw [profile,dite_eq_left i.property]
      exact le_rfl
    refine Routine.congr (y := Groups.Packet.result ∘ request) (w.raise e) ?_
    intro i
    rw [output,dite_eq_left i.property]
    rfl
  · apply Routine.poly
    exact fun f _ => (Word.const _ []).congr fun i =>
      by rw [output,dite_eq_right (f i).property]

theorem run (classification : GI.CFSG) (j : ℕ) : Routine j Attempt.t expanded output := by
  obtain ⟨provider⟩ := descent_of_cfsg classification
  obtain ⟨L,cost⟩ := port_of_provider classification provider
  obtain ⟨R,h⟩ := subsets_service classification
  obtain ⟨⟨S⟩,_⟩ := backends classification
  apply (using_lists L R S (Schedule.flat L) h j).raise
  intro q
  change max q.t (L.price q.b) ≤ q.t
  rw [cost]
  exact max_le le_rfl (max_le q.valid.bound q.valid.fits)

theorem implement {d : Attempt → ℕ} (solver : Routine 0 d expanded output) :
    Implements 0 size d input output := by
  have a : Paid size d (fun q => q.input.length) :=
    (Paid.input _ _).mono fun q => q.size_bound.1
  have b : Paid size d (fun q => 2^q.rank) :=
    (Paid.input _ _).mono fun q => q.size_bound.2
  have p : Implements 0 size d input expanded :=
    Power.grow (b := fun _ => 2) (fun _ _ => .const _ 2) exponent (fun _ => by decide) a b
  exact compose p (solver.cost (output_paid p a))

theorem implementation (classification : GI.CFSG) :
    Implements 0 size Attempt.t input output :=
  implement (run classification 0)

end Attempt

end GIE.Parameters
