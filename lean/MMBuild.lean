import MMBanks
import MMCount
import MMLift
import MMRooted

/-! A finite adaptive search tree. The separator and optimizer choices
do not take a hidden TAR path or unknown U as arguments. -/
namespace MaxMin
open Finset
variable {V N : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
variable {r p q t : ℕ}

inductive Pivot (G : SimpleGraph V) (r p q t : ℕ) (Y A : Finset V)
  | terminal (Z : Finset V) (cost : Z.card*(q+1) ≤ mass r p t*t)
      (bal : Balanced G (free G Y A) univ Z q)
  | stock (Z : Finset V) (B : Finset (Desc G)) (cost : Z.card ≤ 2*lengthQuota r*t)
      (supply : Banks G p q r Y A Z B)

abbrev Policy (G : SimpleGraph V) (r p q t : ℕ) := ∀ Y A, Pivot G r p q t Y A

theorem Layout.policy [Fintype N] (L : Layout G N t) (pos : 0 < p) (bound : p < r*(q+1)) :
    Nonempty (Policy G r p q t) := by
  classical
  suffices g : ∀ Y A, Nonempty (Pivot G r p q t Y A) from
    ⟨fun Y A => Classical.choice (g Y A)⟩
  intro Y A
  let R := free G Y A
  by_cases b : ∃ W ⊆ R, IsInd G W ∧ W.card = mass r p t
  · obtain ⟨W,w,i,c⟩ := b
    obtain ⟨Z,k,F,_,fs,a,z,s⟩ := L.split W univ (p+2*t)
    have small := a.trans (card_le_card (fs.trans inter_subset_left))
    rw [c,mass] at small
    have k' : k ≤ 2 * lengthQuota r :=
      Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left k (Nat.le_succ _)).trans small) (by omega)
    have z' := z.trans (Nat.mul_le_mul_right t k')
    obtain ⟨B,h⟩ := provision pos bound w i c z' s
    exact ⟨.stock Z B z' h⟩
  · obtain ⟨Z,k,F,i,fs,a,z,s⟩ := L.split R univ q
    have small : F.card < mass r p t := by
      by_contra! v
      obtain ⟨W,w,c⟩ := exists_subset_card_eq v
      exact b ⟨W,w.trans (fs.trans inter_subset_left),i.mono w,c⟩
    have cost : Z.card*(q+1) ≤ mass r p t*t := by
      calc
        _ ≤ k*t*(q+1) := Nat.mul_le_mul_right _ z
        _ = k*(q+1)*t := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ (a.trans small.le)
    exact ⟨.terminal Z cost s⟩

noncomputable def leaf (o : Oracle G) (p : ℕ) (Y A Z : Finset V) : Finset (Desc G) := by
  classical
  exact ((traces (Y ∪ Z) (2*p)).filter (fun T => T ∩ Y = A ∧ IsInd G T)).image
    fun T => .cut (components G (Y ∪ Z)) (o.run univ (Y ∪ Z) T)

noncomputable def branches (G : SimpleGraph V) (p q : ℕ) (Y A Z : Finset V) :=
  by classical exact (Z \ Y).powerset.filter fun T =>
      q < T.card ∧ (A ∪ T).card ≤ 2*p ∧ IsInd G (A ∪ T)

noncomputable def harvest (o : Oracle G) {Y A : Finset V} (a : Pivot G r p q t Y A)
    (next : Finset V → Finset V → Finset (Desc G)) : Finset (Desc G) := by
  classical
  exact match a with
  | .terminal Z _ _ => leaf o p Y A Z
  | .stock Z B _ _ => B ∪ (branches G p q Y A Z).biUnion fun T => next (Y ∪ Z) (A ∪ T)

noncomputable def explore (o : Oracle G) (π : Policy G r p q t) :
    ℕ → Finset V → Finset V → Finset (Desc G)
  | 0, Y, A => harvest o (π Y A) (fun _ _ => ∅)
  | b+1, Y, A => harvest o (π Y A) (explore o π b)

variable {U Y A Z : Finset V}

theorem leaf_covers (o : Oracle G) (i : IsInd G U) (c : U.card ≤ 2*p)
    (tr : U ∩ Y = A) (bal : Balanced G (free G Y A) univ Z q) :
    ∃ a ∈ leaf o p Y A Z, a.Covers p q U := by
  classical
  let T := U ∩ (Y ∪ Z)
  have it : IsInd G T := i.mono inter_subset_left
  have ts : T ⊆ Y ∪ Z := inter_subset_right
  have ok : Valid G univ (Y ∪ Z) T := ⟨it,subset_univ _,ts⟩
  have bt : T ∈ traces (Y ∪ Z) (2*p) :=
    mem_traces.mpr ⟨ts,(card_le_card (show T ⊆ U from inter_subset_left)).trans c⟩
  have ty : T ∩ Y = A := by rw [← tr]; unfold T; ext; grind
  let X := components G (Y ∪ Z)
  refine ⟨.cut X (o.run univ (Y ∪ Z) T),?_,o.spec ok,?_⟩
  · exact mem_image.mpr ⟨T,mem_filter.mpr ⟨bt,ty,it⟩,rfl⟩
  · intro C hc
    have sub : U ∩ C ⊆ free G Y A ∩ C := by
      intro x hx
      obtain ⟨u,h⟩ := mem_inter.mp hx
      have m : x ∉ Y ∪ Z := X.away hc h
      exact mem_inter.mpr ⟨rest i tr (mem_sdiff.mpr ⟨u,fun y => m (mem_union_left _ y)⟩),h⟩
    exact bal.after Y hc _ sub (i.mono inter_subset_left)

theorem harvest_covers (o : Oracle G) (a : Pivot G r p q t Y A)
    (next : Finset V → Finset V → Finset (Desc G))
    (i : IsInd G U) (c : U.card ≤ 2*p) (tr : U ∩ Y = A)
    (go : ∀ Y' A', U ∩ Y' = A' → A.card + (q+1) ≤ A'.card →
      ∃ x ∈ next Y' A', x.Covers p q U) :
    ∃ x ∈ harvest o a next, x.Covers p q U := by
  classical
  cases a with
  | terminal Z _ bal => exact leaf_covers o i c tr bal
  | stock Z B _ supply =>
    let T := U ∩ (Z \ Y)
    by_cases cheap : T.card ≤ q
    · obtain ⟨x,hx,g⟩ := supply.useful U c tr cheap
      exact ⟨x,mem_union_left _ hx,g⟩
    have tx : U ∩ (Y ∪ Z) = A ∪ T := by rw [← tr]; unfold T; ext; grind
    have sub : A ∪ T ⊆ U := by rw [← tx]; exact inter_subset_left
    have branch : T ∈ branches G p q Y A Z :=
      mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,by omega,
        (card_le_card sub).trans c,i.mono sub⟩
    have dis : Disjoint A T := by rw [← tr,disjoint_left]; unfold T; grind
    have inc : A.card + (q+1) ≤ (A ∪ T).card := by rw [card_union_of_disjoint dis]; omega
    obtain ⟨x,hx,u⟩ := go _ _ tx inc
    exact ⟨x,mem_union_right _ (mem_biUnion.mpr ⟨T,branch,hx⟩),u⟩

theorem explore_covers (o : Oracle G) (π : Policy G r p q t) (b : ℕ)
    (i : IsInd G U) (c : U.card ≤ 2*p) (tr : U ∩ Y = A)
    (fuel : 2*p < A.card + (b+1)*(q+1)) :
    ∃ x ∈ explore o π b Y A, x.Covers p q U := by
  induction b generalizing Y A with
  | zero =>
    rw [explore]
    apply harvest_covers o _ _ i c tr
    intro Y' A' eq inc
    have s := card_le_card (show A' ⊆ U by rw [← eq];exact inter_subset_left)
    omega
  | succ b ih =>
    rw [explore]
    apply harvest_covers o _ _ i c tr
    intro Y' A' eq inc
    rw [Nat.succ_mul (b+1)] at fuel
    exact ih eq (by omega)

theorem full_deck (o : Oracle G) (π : Policy G r p q t) (bound : p < r*(q+1)) :
    Deck G p q (explore o π (2*r) ∅ ∅) := by
  intro U i _ c
  exact explore_covers o π _ i c (by simp) (by simp; nlinarith)

end MaxMin

