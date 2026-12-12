import MMComponents

/-! A rooted tree decomposition assigns each graph vertex to its top bag.
Below x, region x consists of vertices assigned to its subtree. We use
only the listed elementary consequences of running intersection. -/
namespace MaxMin
open Finset
variable {V N : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
variable {t h : ℕ}

structure Layout (G : SimpleGraph V) (N : Type) (t : ℕ) where
  root : N
  ht : N → ℕ
  bag : N → Finset V
  region : N → Finset V
  child : N → N → Prop
  width : ∀ x, (bag x).card ≤ t
  full : region root = univ
  lower : ∀ ⦃x y⦄, child x y → ht y < ht x
  children : ∀ x, ∀ u ∈ region x, u ∉ bag x → ∃ y, child x y ∧ u ∈ region y
  edge : ∀ x, ∀ ⦃u⦄, u ∈ region x → ∀ ⦃v⦄, v ∉ region x → G.Adj u v → v ∈ bag x
  cross : ∀ ⦃x y⦄, child x y → ∀ ⦃u⦄, u ∈ region y →
    ∀ ⦃v⦄, v ∉ region y → G.Adj u v → v ∈ bag x

def Light (G : SimpleGraph V) (R : Finset V) (h : ℕ) : Prop :=
  ∀ S ⊆ R, IsInd G S → S.card ≤ h

def Balanced (G : SimpleGraph V) (R U B : Finset V) (h : ℕ) : Prop :=
  ∀ C ⊆ U \ B, Whole G C → Light G (R ∩ C) h

omit [Fintype V] [DecidableEq V] in
theorem Light.shrink {R S : Finset V} (l : Light G R h) (sub : S ⊆ R) : Light G S h :=
  fun _ s i => l _ (s.trans sub) i

theorem Balanced.after {R B : Finset V} (a : Balanced G R univ B h) (Y : Finset V)
    {C : Finset V} (hc : C ∈ (components G (Y ∪ B)).parts) : Light G (R ∩ C) h := by
  apply a C _ (components_whole hc)
  intro x hx
  have z : x ∉ Y ∪ B := (components G (Y ∪ B)).away hc hx
  exact mem_sdiff.mpr ⟨mem_univ _,fun m => z (mem_union_right _ m)⟩

namespace Layout
variable [Fintype N] (L : Layout G N t)

include L in
/-- Cut a deepest heavy subtree, charge an independent witness inside it,
and continue only outside that subtree and outside the new bag. -/
theorem split (R U : Finset V) (h : ℕ) :
    ∃ (B : Finset V) (k : ℕ) (F : Finset V), IsInd G F ∧ F ⊆ R ∩ U ∧
      k*(h+1) ≤ F.card ∧ B.card ≤ k*t ∧ Balanced G R U B h := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases easy : Light G (R ∩ U) h
    · exact ⟨∅,0,∅,fun _ a => (notMem_empty _ a).elim,empty_subset _,by simp,by simp,
        fun _ s _ => easy.shrink (inter_subset_inter_left (s.trans sdiff_subset))⟩
    let bad := univ.filter fun x => ¬ Light G ((R ∩ U) ∩ L.region x) h
    have member : L.root ∈ bad := by simp [bad,L.full,easy]
    obtain ⟨x,hx,low⟩ := exists_min_image bad L.ht ⟨_,member⟩
    have big := (mem_filter.mp hx).2
    unfold Light at big
    push Not at big
    obtain ⟨W,hw,wi,wc⟩ := big
    obtain ⟨w,wh⟩ := card_pos.mp (show 0 < W.card by omega)
    let U' := (U \ L.region x) \ L.bag x
    have lu : U' ⊂ U := by
      refine ⟨sdiff_subset.trans sdiff_subset,?_⟩
      intro contra
      have h' := mem_inter.mp (hw wh)
      exact (mem_sdiff.mp (mem_sdiff.mp (contra (mem_inter.mp h'.1).2)).1).2 h'.2
    obtain ⟨B,k,F,fi,fs,fk,bk,bal⟩ := ih U' lu
    have un : ∀ v ∈ F, v ∈ U' := fun _ m => (mem_inter.mp (fs m)).2
    have dj : Disjoint W F := by
      rw [disjoint_left]
      intro v hv vf
      exact (mem_sdiff.mp (mem_sdiff.mp (un v vf)).1).2 (mem_inter.mp (hw hv)).2
    have both : IsInd G (W ∪ F) := by
      apply wi.join fi
      intro u hu v hv e
      have vh := mem_sdiff.mp (un v hv)
      exact vh.2 (L.edge x (mem_inter.mp (hw hu)).2 (mem_sdiff.mp vh.1).2 e)
    have sub : W ∪ F ⊆ R ∩ U :=
      union_subset (hw.trans inter_subset_left) (fs.trans (inter_subset_inter_left lu.1))
    refine ⟨L.bag x ∪ B,k+1,W ∪ F,both,sub,?_,?_,?_⟩
    · rw [card_union_of_disjoint dj, Nat.add_mul, one_mul]
      omega
    · have a := card_union_le (L.bag x) B
      have e := L.width x
      rw [Nat.add_mul, one_mul]
      omega
    · intro C hc whole
      have avoid : ∀ v ∈ C, v ∉ L.bag x := by
        intro v hv z
        exact (mem_sdiff.mp (hc hv)).2 (mem_union_left _ z)
      by_cases meet : ∃ u ∈ C, u ∈ L.region x
      · obtain ⟨u,hu,ux⟩ := meet
        obtain ⟨y,cy,uy⟩ := L.children x u ux (avoid _ hu)
        have cl : ClosedIn G C (L.region y) := by
          intro a _ ay b hb e
          by_contra by'
          exact avoid b hb (L.cross cy ay by' e)
        have incl := whole _ cl hu uy
        have small : Light G ((R ∩ U) ∩ L.region y) h := by
          by_contra g
          exact (Nat.not_le_of_lt (L.lower cy)) (low y (mem_filter.mpr ⟨mem_univ _,g⟩))
        exact small.shrink (by intro v hv; have := hc (mem_inter.mp hv).2; grind)
      · apply bal C _ whole
        intro v hv
        have := hc hv
        unfold U'
        grind

end Layout
end MaxMin

