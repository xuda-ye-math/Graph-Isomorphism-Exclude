module

public import GIMachine.Quartic.Affine.Advance.Join
public import GIMachine.Quartic.Affine.Advance.Assemble

@[expose] public section

/-!
# Empty and retained letter packets in the centralizer chain
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {K : ∀ a, (M a).NormalNode} {a R : α → ℕ}

omit [∀ a, DecidableEq (P a)] in
theorem emptyCover
    {U : ∀ i, (M i).NormalNode} (hl : ∀ i, (U i).group ≤ (K i).group)
    (hs : ∀ i, (U i).group ≤ (M i).Scalars)
    (hu : PermList Γ (fun i => (U i).gens.map (u i))) :
    Covered Γ u (fun i => (Frame.Packet.empty (K i) (U i) (hl i) (hs i)).cover) := by
  refine ⟨Num.const _ 0,Num.const _ 0,(Num.const _ 0).put,hu,?_⟩
  have hn := Atom.Probe.count (l := fun i => (U i).gens) (f := fun i => u i) hu
  apply Word.congr (SumRows.ones (fun i => (U i).gens) (Num.const _ 0) hn)
  intro i
  dsimp only
  erw [cover_letters]
  apply congrArg (Codec.permutation 0).list.put
  apply List.map_congr_left
  intro y _
  exact Subsingleton.elim _ _

omit [∀ a, DecidableEq (P a)] in
theorem skipCover (K : ∀ i, (M i).NormalNode) :
    Covered Γ u (fun i => (Frame.Packet.skip (K i)).cover) :=
  emptyCover (U := fun _ => Search.Node.bot _ _) (fun _ => bot_le) (fun _ => bot_le)
    (PermList.empty _)

theorem skipped (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
    (A : ∀ i, (M i).Advance (K i) (a i) (R i))
    (hk : PermList Γ (fun i => (K i).gens.map (u i)))
    (hn : Num Γ (fun i => (A i).quotient.size))
    (hf : PermList Γ (fun i => (M i).gens.map (A i).quotient.map))
    (he : ∀ i, (A i).packet = Frame.Packet.skip (K i)) :
    Word Γ (fun i => advanceCode (u i) (A i)) := by
  refine (Advanced.write (A := A) ⟨nextRows h v K A hk hn hf,hn,hf,?_⟩)
  apply Covered.read
  exact (skipCover (Γ := Γ) (u := u) K).write.congr fun i => by rw [he i]

theorem assembles : Assembles where
  finish := by
    intro α Γ p d m a R hp P fin eq M nz u x h _ he K hk hs
    apply Packed.write
    refine ⟨Num.const _ 0,?_,?_⟩
    · exact SumRows.ones (fun i => (M i).gens) (Num.const _ 0) h.count
    · exact emptyCover (K := K) (U := K) (fun _ => le_rfl) hs hk
  prepend := by
    intro α Γ p d m a R hp P fin eq M nz u x h v he hs K A B ha hb
    have ha' := Advanced.read ha
    have hb' := Packed.read hb
    apply Packed.write
    refine ⟨ha'.size.add hb'.size,?_,?_⟩
    · exact SumRows.direct (fun i => (M i).gens) (fun i => (A i).quotient.map)
        (fun i => (B i).map) ha'.size hb'.size ha'.maps hb'.maps
    · exact joinCover h.degree v ha'.cover hb'.cover
        (fun i => (A i).smaller) (fun i => (A i).centralized) (fun i => (A i).silent)

end GI.RAM.First.Quartic.Inflation.Affine.Principal
