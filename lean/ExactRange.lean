import HighCover

/-!
Remove the remaining interval counts. All subtractions below are natural
subtractions. The last correction first becomes possible
at N = 512, for 86 ≤ t ≤ 90. The pair (90,512) minimizes N/t among these cases.
-/

namespace Thresholds
open Finset
open scoped Classical

variable {t x y z u d a b N : ℕ}

def C (t N a b : ℕ) : ℕ := N / b + 1 - ((t + (a - 1)) / a)

def Q (t N a b : ℕ) : ℕ :=
  C t N a b + C t N (20*a) (20*b) -
    (C t N (4*a) (4*b) + C t N (5*a) (5*b))

def closedForm (t N : ℕ) : ℕ :=
  (N + 1) / 2 + (min (N / 2) (t - 1) +
    (C t N 2 8 - (C t N 8 40 + (Q t N 6 32 + Q t N 90 512))))

theorem interval_card (t N a b : ℕ) : (interval t N a b).card = C t N a b :=
  Nat.card_Icc _ _

theorem mem_interval (ha : 0 < a) (hb : 0 < b) :
    x ∈ interval t N a b ↔ t ≤ x*a ∧ x*b ≤ N := by
  rw [interval,mem_Icc,Nat.le_div_iff_mul_le hb,← Nat.lt_succ_iff,
      Nat.div_lt_iff_lt_mul ha,Nat.succ_mul]
  omega

def multiples (t N a b d : ℕ) : Finset ℕ :=
  (interval t N a b).filter (fun x => d ∣ x)

theorem multiple_count (t N : ℕ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    (multiples t N a b d).card = C t N (d*a) (d*b) := by
  have he : multiples t N a b d =
      (interval t N (d*a) (d*b)).image (fun i => i*d) := by
    ext x
    rw [multiples,mem_filter,mem_interval ha hb,mem_image]
    constructor
    · rintro ⟨hx,⟨i,rfl⟩⟩
      refine ⟨i,?_,Nat.mul_comm i d⟩
      rw [mem_interval (Nat.mul_pos hd ha) (Nat.mul_pos hd hb),
          ← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm i d]
      exact hx
    · rintro ⟨i,hi,rfl⟩
      rw [mem_interval (Nat.mul_pos hd ha) (Nat.mul_pos hd hb),
          ← Nat.mul_assoc,← Nat.mul_assoc] at hi
      exact ⟨hi,⟨i,Nat.mul_comm i d⟩⟩
  rw [he,card_image_of_injOn,interval_card]
  intro i _ j _ h
  exact Nat.eq_of_mul_eq_mul_right hd h

theorem good_card (t N : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (good t N a b).card = Q t N a b := by
  have h1 : good t N a b =
      interval t N a b \ (multiples t N a b 4 ∪ multiples t N a b 5) := by
    ext x
    simp only [good,multiples,mem_filter,excluded,mem_sdiff,mem_union]
    constructor
    · rintro ⟨hx,h4,h5⟩
      exact ⟨hx, fun h => h.elim (fun h => h4 h.2) (fun h => h5 h.2)⟩
    · rintro ⟨hx,hn⟩
      exact ⟨hx,fun h => hn (.inl ⟨hx,h⟩),fun h => hn (.inr ⟨hx,h⟩)⟩
  have h2 : multiples t N a b 4 ∩ multiples t N a b 5 = multiples t N a b 20 := by
    ext x
    simp only [multiples,mem_inter,mem_filter]
    constructor
    · rintro ⟨⟨hx,h4⟩,⟨_,h5⟩⟩
      exact ⟨hx, (by decide : Nat.Coprime 4 5).mul_dvd_of_dvd_of_dvd h4 h5⟩
    · rintro ⟨hx,h20⟩
      exact ⟨⟨hx,dvd_trans (by decide : 4 ∣ 20) h20⟩,
        ⟨hx,dvd_trans (by decide : 5 ∣ 20) h20⟩⟩
  have h3 : multiples t N a b 4 ∪ multiples t N a b 5 ⊆ interval t N a b :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have he := card_union_add_card_inter (multiples t N a b 4) (multiples t N a b 5)
  rw [h2, multiple_count t N ha hb (by decide : 0 < 20),
    multiple_count t N ha hb (by decide : 0 < 4),
    multiple_count t N ha hb (by decide : 0 < 5)] at he
  rw [h1,card_sdiff_of_subset h3,interval_card,Q]
  omega

/-- An arithmetic expression for the unrestricted maximum whenever N < 6t. -/
theorem closed_form (ht : 1 ≤ t) (hb : N < 6*t) :
    maxCard t N = closedForm t N := by
  rw [exact_six ht hb,formula,interval_card,interval_card,
      good_card t N (by decide : 0 < 6) (by decide : 0 < 32),
      good_card t N (by decide : 0 < 90) (by decide : 0 < 512)]
  rfl

example : maxCard 90 512 = 363 := by
  rw [closed_form (by decide) (by decide)]
  decide

end Thresholds
