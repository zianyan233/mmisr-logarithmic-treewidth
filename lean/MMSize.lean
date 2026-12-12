import MMBuild

/-! Width dependence of the actual list and of every relay-trace enumeration. -/
namespace MaxMin
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
variable {r p q t b : ℕ} {Y A Z : Finset V}

def pitch (r t : ℕ) := 2 * lengthQuota r * t
def coeff (r : ℕ) := 6 * r * lengthQuota r
def budget (r t b : ℕ) := (2 * coeff r + 8) * t + b * (pitch r t + 1)

omit [Fintype V] in
theorem terminal_cost (bound : p < r*(q+1)) (wide : Y.card ≤ 2*r*pitch r t)
    (cost : Z.card*(q+1) ≤ mass r p t*t) :
    (Y ∪ Z).card * p ≤ coeff r*t*(p+t) := by
  have z : Z.card*p ≤ r*(mass r p t*t) := calc
    _ ≤ Z.card*(r*(q+1)) := Nat.mul_le_mul_left _ bound.le
    _ = r*(Z.card*(q+1)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ cost
  have s := Nat.mul_le_mul_right p (card_union_le Y Z)
  rw [Nat.add_mul] at s
  have y := Nat.mul_le_mul_right p wide
  unfold coeff
  unfold pitch at y
  unfold mass at z
  nlinarith [Nat.zero_le (r * lengthQuota r * t * t)]

theorem harvest_size (o : Oracle G) (a : Pivot G r p q t Y A)
    (next : Finset V → Finset V → Finset (Desc G))
    (positive : 0 < p) (tight : 0 < t) (bound : p < r*(q+1))
    (wide : Y.card ≤ 2*r*pitch r t)
    (step : ∀ Z T, Z.card ≤ pitch r t →
      (next (Y ∪ Z) (A ∪ T)).card ≤ b ∧
      ∀ x ∈ next (Y ∪ Z) (A ∪ T), x.wall.card*p ≤ coeff r*t*(p+t)) :
    (harvest o a next).card ≤ 2^((2*coeff r+8)*t) + 2^pitch r t*b ∧
      ∀ x ∈ harvest o a next, x.wall.card*p ≤ coeff r*t*(p+t) := by
  classical
  cases a with
  | terminal Z cost _ =>
    have l := terminal_cost bound wide cost
    have e := trace_bound (Y ∪ Z) positive (le_refl (2*p)) l
    change (leaf o p Y A Z).card ≤ _ ∧ ∀ x ∈ leaf o p Y A Z, _
    unfold leaf
    constructor
    · exact card_image_le.trans ((card_le_card (filter_subset _ _)).trans
        (e.trans (Nat.le_add_right _ _)))
    · intro x hx
      obtain ⟨_,_,rfl⟩ := mem_image.mp hx
      exact l
  | stock Z B cost supply =>
    let D := branches G p q Y A Z
    let F := fun T => next (Y ∪ Z) (A ∪ T)
    change (B ∪ D.biUnion F).card ≤ _ ∧ ∀ x ∈ B ∪ D.biUnion F, _
    constructor
    · have z : D.card ≤ 2^pitch r t := by
        have c : D.card ≤ ((Z \ Y).powerset).card := card_le_card (filter_subset _ _)
        rw [card_powerset] at c
        exact c.trans (Nat.pow_le_pow_right (by decide)
          ((card_le_card sdiff_subset).trans cost))
      have small : 2*r+1 ≤ 2^((2*coeff r+8)*t) := by
        apply (Nat.lt_two_pow_self (n:=2*r+1)).le.trans
        apply Nat.pow_le_pow_right (by decide)
        apply LE.le.trans _ (Nat.le_mul_of_pos_right _ tight)
        unfold coeff lengthQuota
        nlinarith
      have children : (D.biUnion F).card ≤ 2^pitch r t*b := calc
        _ ≤ ∑ T ∈ D, (F T).card := card_biUnion_le
        _ ≤ ∑ _ ∈ D, b := sum_le_sum fun T _ => (step Z T cost).1
        _ = D.card*b := sum_const_nat (by intros; rfl)
        _ ≤ _ := Nat.mul_le_mul_right _ z
      exact (card_union_le _ _).trans (Nat.add_le_add (supply.size.trans small) children)
    · intro x hx
      rcases mem_union.mp hx with left|right
      · rw [supply.walls x left,card_empty];simp
      obtain ⟨T,_,u⟩ := mem_biUnion.mp right
      exact (step Z T cost).2 x u


theorem explore_size (o : Oracle G) (π : Policy G r p q t)
    (positive : 0 < p) (tight : 0 < t) (bound : p < r*(q+1))
    (wide : Y.card + b * pitch r t ≤ 2*r*pitch r t) :
    (explore o π b Y A).card ≤ 2^budget r t b ∧
      ∀ x ∈ explore o π b Y A, x.wall.card*p ≤ coeff r*t*(p+t) := by
  induction b generalizing Y A with
  | zero =>
    rw [explore]
    have s := harvest_size o (π Y A) (fun _ _ => ∅) (b:=0)
      positive tight bound (by omega) (by intros; simp)
    simpa only [mul_zero,zero_mul,add_zero,budget] using s
  | succ b ih =>
    rw [explore]
    rw [Nat.succ_mul] at wide
    have s := harvest_size o (π Y A) (explore o π b) (b:=2^budget r t b)
      positive tight bound (by omega) (by
        intro Z T c
        have := card_union_le Y Z
        exact ih (by omega))
    refine ⟨s.1.trans ?_,s.2⟩
    rw [← pow_add]
    have g : 2^((2*coeff r+8)*t) ≤ 2^(pitch r t + budget r t b) :=
      Nat.pow_le_pow_right (by decide) (by unfold budget; omega)
    have h : budget r t (b+1) = pitch r t + budget r t b + 1 := by
      unfold budget; rw [Nat.add_mul b]; omega
    rw [h,pow_succ]
    omega

omit [Fintype V] in
theorem wall_pair {a b : Desc G} (positive : 0 < p)
    (wa : a.wall.card*p ≤ coeff r*t*(p+t))
    (wb : b.wall.card*p ≤ coeff r*t*(p+t)) :
    (traces (a.wall ∪ b.wall) p).card ≤ 2^((4*coeff r+8)*t) := by
  have e : (a.wall ∪ b.wall).card*p ≤ (2 * coeff r)*t*(p+t) := by
    have c := Nat.mul_le_mul_right p (card_union_le a.wall b.wall)
    rw [Nat.add_mul] at c
    nlinarith
  have := trace_bound _ positive (show p ≤ 2*p by omega) e
  rwa [← mul_assoc 2 2 (coeff r)] at this

omit [DecidableEq V] [Fintype V] in
theorem endpoint_size {I J : Finset V} {D : Finset (Desc G)}
    (h : ∀ x ∈ D, x.wall.card*p ≤ coeff r*t*(p+t)) :
    ∀ x ∈ endpoints I J D, x.wall.card*p ≤ coeff r*t*(p+t) := by
  classical
  intro x hx
  simp only [endpoints,mem_insert] at hx
  rcases hx with rfl|rfl|g
  · simp [Desc.wall]
  · simp [Desc.wall]
  exact h x g

end MaxMin

