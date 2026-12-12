import MMDesc
import MMSplit

/-! Batching small components by total weight. -/
namespace MaxMin
open Finset

theorem groups {E : Type} [DecidableEq E] (w : E → ℕ) {p h : ℕ}
    (pp : 0 < p) (small : p ≤ h) (K : ℕ) (S : Finset E)
    (bounded : ∀ C ∈ S, w C ≤ h) (rich : K * (2*h) ≤ ∑ C ∈ S, w C) :
    ∃ F : Finset (Finset E), F.card = K ∧ (F : Set (Finset E)).PairwiseDisjoint id ∧
      ∀ A ∈ F, A ⊆ S ∧ p ≤ ∑ C ∈ A, w C := by
  induction K generalizing S with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ K ih =>
    rw [Nat.succ_mul] at rich
    let candidates := S.powerset.filter fun A => p ≤ ∑ C ∈ A, w C
    have init : S ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),by omega⟩
    obtain ⟨A,g,m⟩ := exists_min_image candidates Finset.card ⟨_,init⟩
    obtain ⟨a1,a2⟩ := mem_filter.mp g
    have sub := mem_powerset.mp a1
    have an : A.Nonempty := by
      by_contra z
      rw [not_nonempty_iff_eq_empty.mp z,sum_empty] at a2
      omega
    obtain ⟨C,hc⟩ := an
    have light : ∑ z ∈ A.erase C, w z < p := by
      by_contra! bad
      have : A.card ≤ (A.erase C).card :=
        m _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset C A).trans sub),bad⟩)
      exact (not_le.mpr (card_lt_card (erase_ssubset hc))) this
    have enough : K*(2*h) ≤ ∑ z ∈ S \ A, w z := by
      have := sum_sdiff (f:=w) sub
      have := sum_erase_add A w hc
      have := bounded C (sub hc)
      omega
    obtain ⟨F,c,d,u⟩ := ih (S \ A) (fun e he => bounded e (mem_sdiff.mp he).1) enough
    have old : ∀ B ∈ F, Disjoint A B := by
      intro B hb
      rw [disjoint_left]
      exact fun _ ha b => (mem_sdiff.mp ((u B hb).1 b)).2 ha
    have nf : A ∉ F := fun a => disjoint_left.mp (old A a) hc hc
    refine ⟨insert A F,by rw [card_insert_of_notMem nf,c],?_,?_⟩
    · intro B hb C' hc' ne
      rcases mem_insert.mp hb with rfl|hb <;> rcases mem_insert.mp hc' with e|hc'
      · exact (ne e.symm).elim
      · exact old _ hc'
      · subst C'; exact (old _ hb).symm
      · exact d hb hc' ne
    · intro B hb
      rcases mem_insert.mp hb with e|hb
      · exact e.symm ▸ And.intro sub a2
      · exact ⟨(u B hb).1.trans sdiff_subset,(u B hb).2⟩

namespace Cut
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
variable {X : Cut G} {A : Finset (Finset V)}

theorem support (s : A ⊆ X.parts) (W : Finset V) :
    (W ∩ A.biUnion id).card = ∑ C ∈ A, (W ∩ C).card := by
  have e : W ∩ A.biUnion id = A.biUnion fun C => W ∩ C := by
    ext x
    simp only [mem_inter,mem_biUnion,id_eq]
    grind
  rw [e]
  apply card_biUnion
  intro B hb C hc ne
  exact (X.distinct (s hb) (s hc) ne).mono inter_subset_right inter_subset_right

theorem stock (X : Cut G) {K p h : ℕ} (ph : 0 < p) (le : p ≤ h) (W : Finset V)
    (cap : ∀ C ∈ X.parts, (W ∩ C).card ≤ h)
    (many : K * (2*h) + (W ∩ X.wall).card ≤ W.card) :
    ∃ F : Finset (Finset (Finset V)), F.card = K ∧
      (F : Set (Finset (Finset V))).PairwiseDisjoint id ∧
      ∀ A ∈ F, A ⊆ X.parts ∧ p ≤ (W ∩ A.biUnion id).card := by
  have := X.total W
  obtain ⟨F,c,d,u⟩ := groups (fun C => (W ∩ C).card) ph le K X.parts cap (by omega)
  exact ⟨F,c,d,fun A ha => ⟨(u A ha).1, by rw [support (u A ha).1];exact (u A ha).2⟩⟩

theorem cheap {F : Finset (Finset (Finset V))}
    (s : ∀ A ∈ F, A ⊆ X.parts) (d : (F : Set (Finset (Finset V))).PairwiseDisjoint id)
    (U : Finset V) {q : ℕ} (count : U.card < F.card * (q+1)) :
    ∃ A ∈ F, (U ∩ A.biUnion id).card ≤ q := by
  have total := X.total U
  have sub : F.biUnion id ⊆ X.parts := by
    intro C hc
    obtain ⟨A,ha,g⟩ := mem_biUnion.mp hc
    exact s A ha g
  have a : (∑ A ∈ F, (U ∩ A.biUnion id).card) ≤ U.card := by
    rw [sum_congr rfl (fun A ha => support (s A ha) U)]
    have bound : (∑ C ∈ F.biUnion id, (U ∩ C).card) ≤ ∑ C ∈ X.parts, (U ∩ C).card :=
      sum_le_sum_of_subset sub
    rw [sum_biUnion d] at bound
    simp only [id_eq] at bound
    omega
  have lt : (∑ A ∈ F, (U ∩ A.biUnion id).card) < ∑ _ ∈ F, (q+1) := by
    rw [sum_const_nat (f:=fun _ => q+1) (m:=q+1) (by intros; rfl)]
    exact a.trans_lt count
  obtain ⟨A,ha,z⟩ := exists_lt_of_sum_lt lt
  exact ⟨A,ha,by omega⟩

end Cut
end MaxMin

