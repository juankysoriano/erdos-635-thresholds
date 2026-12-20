import Sharp635

/-!
Sharpness of the odd-vertex inequality. This five-for-four exchange concerns
the induced graph off the free even set. It does not refute the identity
for the whole independence number at (49,728).
-/

namespace Thresholds
open Finset

def five : Finset ℕ := {392, 504, 648, 686, 728}
def holes : Finset ℕ := {343, 441, 567, 637}
def rest : Finset ℕ := odds 728 \ holes

theorem five_mem {x : ℕ} : x ∈ five ↔
    x = 392 ∨ x = 504 ∨ x = 648 ∨ x = 686 ∨ x = 728 := by simp [five]

theorem holes_mem {x : ℕ} : x ∈ holes ↔
    x = 343 ∨ x = 441 ∨ x = 567 ∨ x = 637 := by simp [holes]

theorem five_basic : ∀ x ∈ five, x ∈ Icc 1 728 ∧ x % 2 = 0 := by
  intro x hx
  rw [mem_Icc]
  rw [five_mem] at hx
  omega

theorem five_valid : Admissible 49 five := by
  unfold Admissible
  decide

theorem five_nonfree : ∀ x ∈ five, ¬Free 49 x := by
  intro x hx hf
  rcases five_mem.mp hx with rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ¬49 < 49) (hf.2 49 (by decide) (by decide))
  · exact (by decide : ¬63 < 49) (hf.2 63 (by decide) (by decide))
  · exact (by decide : ¬81 < 49) (hf.2 81 (by decide) (by decide))
  · exact (by decide : ¬343 < 49) (hf.2 343 (by decide) (by decide))
  · exact (by decide : ¬91 < 49) (hf.2 91 (by decide) (by decide))

set_option maxHeartbeats 1000000 in
theorem finite_cross : ∀ i : Fin 729, i.val % 2 = 1 → i.val ∉ holes → ∀ e ∈ five,
    (49 ≤ e - i.val → ¬(e - i.val) ∣ e) ∧ (49 ≤ i.val - e → ¬(i.val - e) ∣ i.val) := by
  decide +kernel

theorem cross {i e : ℕ} (hi : i ∈ rest) (he : e ∈ five) :
    (49 ≤ e - i → ¬(e - i) ∣ e) ∧ (49 ≤ i - e → ¬(i - e) ∣ i) := by
  obtain ⟨ho,hn⟩ := mem_sdiff.mp hi
  obtain ⟨_,hb,hodd⟩ := mem_odds.mp ho
  exact finite_cross ⟨i,by omega⟩ hodd hn e he

theorem sharp_example : ∃ S ⊆ Icc 1 728, Admissible 49 S ∧
    (∀ x ∈ S, ¬Free 49 x) ∧ S.card = (728 + 1) / 2 + 1 := by
  have ro : rest ⊆ odds 728 := sdiff_subset
  have rsub : rest ⊆ Icc 1 728 := ro.trans (filter_subset _ _)
  have fsub : five ⊆ Icc 1 728 := fun x hx => (five_basic x hx).1
  refine ⟨rest ∪ five, union_subset rsub fsub, ?_, ?_, ?_⟩
  · intro x hx y hy hgap
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact odd_not_adjacent (by decide : 1 ≤ 49) (.inl (mem_odds.mp (ro hx)).2.2)
        (.inl (mem_odds.mp (ro hy)).2.2) (.inl (mem_odds.mp (ro hx)).2.2) hgap
    · exact (cross hx hy).1 hgap
    · exact (cross hy hx).2 hgap
    · exact five_valid x hx y hy hgap
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · intro hf
      have := (mem_odds.mp (ro hx)).2.2
      have := hf.1
      omega
    · exact five_nonfree x hx
  · have hsub : holes ⊆ odds 728 := by
      intro i hi
      rw [mem_odds]
      rw [holes_mem] at hi
      omega
    have d : Disjoint rest five := by
      apply disjoint_left.mpr
      intro x hx hy
      have := (mem_odds.mp (ro hx)).2.2
      have := (five_basic x hy).2
      omega
    rw [card_union_of_disjoint d]
    unfold rest
    rw [card_sdiff_of_subset hsub, odds_card, show holes.card = 4 by decide,
      show five.card = 5 by decide]

end Thresholds
