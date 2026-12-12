import MMBase

/-! Routing by a capped component-overlap score. -/
namespace MaxMin.Cut
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
variable (X : Cut G) (H D : Finset V) (q : ℕ)

def fee (C : Finset V) : ℕ := min q (min (H ∩ C).card (D ∩ C).card)
def score : ℕ := (H ∩ D ∩ X.wall).card + ∑ C ∈ X.parts, fee H D q C

def Mix (R : Finset (Finset V)) (A : Finset V) : Prop :=
  IsInd G A ∧ A ∩ X.wall = H ∩ D ∩ X.wall ∧
  ∀ C ∈ X.parts, (C ∈ R → A ∩ C = H ∩ C) ∧ (C ∉ R → A ∩ C = D ∩ C)

variable {X H D q} {A C : Finset V} {R : Finset (Finset V)} {p : ℕ}

theorem Mix.floor (m : X.Mix H D R A) (hc : C ∈ X.parts) :
    X.score H D q ≤ (A \ C).card + q := by
  have e : (A \ C) ∩ X.wall = H ∩ D ∩ X.wall := by
    rw [← m.2.1]
    ext x
    have := @X.away _ hc x
    grind
  have s : ∑ B ∈ X.parts.erase C, fee H D q B ≤
      ∑ B ∈ X.parts, ((A \ C) ∩ B).card := by
    refine le_trans ?_ (sum_le_sum_of_subset (erase_subset C X.parts))
    apply sum_le_sum
    intro B hb
    obtain ⟨hne,hb⟩ := mem_erase.mp hb
    have hd := X.distinct hb hc hne
    have eq : (A \ C) ∩ B = A ∩ B := by
      ext x
      have : x ∈ B → x ∉ C := fun hx => disjoint_left.mp hd hx
      grind
    rw [eq]
    by_cases r : B ∈ R
    · rw [(m.2.2 B hb).1 r]
      exact le_trans (min_le_right ..) (min_le_left ..)
    · rw [(m.2.2 B hb).2 r]
      exact le_trans (min_le_right ..) (min_le_right ..)
  have t := X.total (A \ C)
  rw [e] at t
  unfold score
  have := sum_erase_add _ (fee H D q) hc
  have : fee H D q C ≤ q := min_le_left ..
  omega

theorem Mix.advance (m : X.Mix H D R A) (i : IsInd G D) (hc : C ∈ R)
    (hR : R ⊆ X.parts) : X.Mix H D (R.erase C) ((A \ C) ∪ (D ∩ C)) := by
  have uc := hR hc
  have hw : A ∩ X.wall ⊆ D := by rw [m.2.1]; grind
  refine ⟨X.splice uc m.1 i hw,?_,?_⟩
  · rw [← m.2.1]
    ext x
    have := @X.away _ uc x
    grind
  · intro B hb
    by_cases bc : B = C
    · subst B
      exact ⟨by simp,fun _ => by ext; grind⟩
    · have hd := X.distinct hb uc bc
      have eq : ((A \ C) ∪ (D ∩ C)) ∩ B = A ∩ B := by
        ext x
        have : x ∈ B → x ∉ C := fun hx => disjoint_left.mp hd hx
        grind
      rw [eq]
      simpa only [mem_erase, and_iff_right bc] using m.2.2 B hb

theorem Mix.finish (m : X.Mix H D R A) (hR : R ⊆ X.parts) (i : IsInd G D)
    (a : p ≤ A.card) (d : p ≤ D.card) (s : p + q ≤ X.score H D q) : TAR G p A D := by
  induction R using Finset.strongInductionOn generalizing A with
  | _ R ih =>
    by_cases hR' : R.Nonempty
    · obtain ⟨C,hc⟩ := hR'
      have b := m.floor (q:=q) (hR hc)
      have l : p ≤ (A \ C).card := by omega
      have y := m.advance i hc hR
      have l' : p ≤ ((A \ C) ∪ (D ∩ C)).card := l.trans (card_le_card subset_union_left)
      have e : Eligible G p (A \ C) := ⟨m.1.mono sdiff_subset, l⟩
      exact TAR.trans (.step ⟨m.1,a⟩ e (.inr sdiff_subset))
        (.trans (.step e ⟨y.1,l'⟩ (.inl subset_union_left))
          (ih _ (erase_ssubset hc) y ((erase_subset C R).trans hR) l'))
    · apply TAR.step ⟨m.1,a⟩ ⟨i,d⟩
      left
      intro x hx
      by_cases w : x ∈ X.wall
      · have h : x ∈ A ∩ X.wall := mem_inter.mpr ⟨hx,w⟩
        rw [m.2.1] at h
        exact (mem_inter.mp (mem_inter.mp h).1).2
      obtain ⟨B,⟨hb,hx'⟩,_⟩ := X.unique x w
      have h := mem_inter.mpr ⟨hx,hx'⟩
      rw [(m.2.2 B hb).2 (fun g => hR' ⟨B,g⟩)] at h
      exact (mem_inter.mp h).1

theorem route (X : Cut G) (h : IsInd G H) (i : IsInd G D)
    (s : p + q ≤ X.score H D q) : TAR G p H D := by
  let A := H \ (X.wall \ D)
  have sub : A ⊆ H := sdiff_subset
  have m : X.Mix H D X.parts A := by
    refine ⟨h.mono sub, ?_, ?_⟩
    · ext; unfold A; grind
    intro C hc
    refine ⟨fun _ => ?_, fun bad => (bad hc).elim⟩
    ext x
    have := @X.away _ hc x
    unfold A
    grind
  have t := X.total A
  rw [m.2.1] at t
  have l : ∑ C ∈ X.parts, fee H D q C ≤ ∑ C ∈ X.parts, (A ∩ C).card := by
    apply sum_le_sum
    intro C hc
    rw [(m.2.2 C hc).1 hc]
    exact le_trans (min_le_right ..) (min_le_left ..)
  have l' : ∑ C ∈ X.parts, fee H D q C ≤ ∑ C ∈ X.parts, (D ∩ C).card :=
    sum_le_sum fun _ _ => le_trans (min_le_right ..) (min_le_right ..)
  have a := X.total D
  have e : (H ∩ D ∩ X.wall).card ≤ (D ∩ X.wall).card := card_le_card (by grind)
  have la : p ≤ A.card := by unfold score at s; omega
  have ld : p ≤ D.card := by unfold score at s; omega
  exact .trans (.step ⟨h,la.trans (card_le_card sub)⟩ ⟨m.1,la⟩ (.inr sub))
    (m.finish (Subset.refl _) i la ld s)

theorem score_bound (X : Cut G) {U : Finset V} (q : ℕ) (w : U ∩ X.wall ⊆ H ∩ D)
    (a : ∀ C ∈ X.parts, (U ∩ C).card ≤ q)
    (b : ∀ C ∈ X.parts, (U ∩ C).card ≤ (H ∩ C).card)
    (d : ∀ C ∈ X.parts, (U ∩ C).card ≤ (D ∩ C).card) :
    U.card ≤ X.score H D q := by
  rw [← X.total U, score]
  exact Nat.add_le_add (card_le_card fun _ hx => mem_inter.mpr ⟨w hx,(mem_inter.mp hx).2⟩)
    (sum_le_sum fun C hc => le_min (a C hc) (le_min (b C hc) (d C hc)))

end MaxMin.Cut

