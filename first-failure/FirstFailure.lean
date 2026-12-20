import ExactRange

/-!
The expression in Foundation-0/math0 PR 271 has a first drop at a multiple
of eight for every positive threshold. Equality never returns. This file
uses the definitions and proofs in erdos-635-thresholds v1.0.0.
-/

namespace Thresholds.Window
open Finset
open scoped Classical

variable {t x y z N : ℕ} {S : Finset ℕ}

def base (t N : ℕ) := odds N ∪ low t N
def block (t N : ℕ) := (Icc (4*t) N).filter fun x => 8 ∣ x
def F (t N : ℕ) := (N+1)/2 + min (N/2) (t-1) + C t N 2 8

/-- First length with two conflicting high multiples of eight. -/
def firstEdge (t : ℕ) :=
  min (min (16*((t+1)/2)) (24*((t+3)/4))) (min (32*((t+5)/6)) (40*((t+7)/8)))

def firstDrop (t : ℕ) := min (8*t) (firstEdge t)

theorem mem_block : x ∈ block t N ↔ 4*t ≤ x ∧ x ≤ N ∧ 8 ∣ x := by
  simp only [block, mem_filter, mem_Icc, and_assoc]

theorem mem_base : x ∈ base t N ↔ 1 ≤ x ∧ x ≤ N ∧ (x % 2 = 1 ∨ x < 2*t) := by
  rw [base,mem_union,mem_odds,mem_low]
  omega

theorem base_card (t N : ℕ) : (base t N).card = (N+1)/2 + min (N/2) (t-1) := by
  have hd : Disjoint (odds N) (low t N) := by
    refine disjoint_left.mpr ?_
    intro x h j
    rw [mem_odds] at h
    rw [mem_low] at j
    omega
  rw [base,card_union_of_disjoint hd,odds_card,low_card]

theorem block_card (t N : ℕ) : (block t N).card = C t N 2 8 := by
  have he : block t N = (interval t N 2 8).image (fun i => 8 * i) := by
    ext x
    rw [mem_block,mem_image]
    unfold interval
    constructor
    · intro h
      exact ⟨x / 8, mem_Icc.mpr (by omega), by omega⟩
    · rintro ⟨i, hi, h⟩
      rw [mem_Icc] at hi
      omega
  rw [he,card_image_of_injOn,interval_card]
  intro a _ b _ hab
  dsimp at hab
  omega

/-- A collision at an ordinary moving label forces a forbidden pair. -/
def tag (t x : ℕ) :=
  if x % 2 = 1 ∨ x < 2*t then x else
  if x < 4*t ∨ x % 4 = 2 then x/2 else 3*(x/4)

theorem tag_range (h : x ∈ Icc 1 N) (hx : x ∉ block t N) :
    tag t x ∈ base t N := by
  rw [mem_Icc] at h
  rw [mem_block] at hx
  rw [mem_base,tag]
  split
  · omega
  split <;> omega

theorem collision (lo : 1 ≤ x) (hlt : x < y) (he : tag t x = tag t y) :
    t ≤ y - x ∧ (y-x) ∣ y := by
  unfold tag at he
  split at he <;> split at he <;> try omega
  all_goals repeat' first | omega | split at he
  all_goals
    constructor
    · omega
    · first | exact ⟨2, by omega⟩ | exact ⟨4, by omega⟩ | exact ⟨3, by omega⟩

theorem block_bound (t N : ℕ) : maxCard t N ≤ (base t N).card + best t (block t N) := by
  apply best_le
  intro S hs ha
  have h1 : (S ∩ block t N).card ≤ best t (block t N) :=
    le_best inter_subset_right (ha.subset inter_subset_left)
  have h2 : (S \ block t N).card ≤ (base t N).card := by
    have hlt : ∀ x ∈ S \ block t N, ∀ y ∈ S \ block t N, x < y → tag t x ≠ tag t y := by
      intro x hx y hy h he
      obtain ⟨hxs,_⟩ := mem_sdiff.mp hx
      obtain ⟨hys,_⟩ := mem_sdiff.mp hy
      obtain ⟨hg,hd⟩ := collision (mem_Icc.mp (hs hxs)).1 h he
      exact ha x hxs y hys hg hd
    refine card_le_card_of_injOn (tag t) (fun x hx =>
      tag_range (hs (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2) ?_
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact (hlt x hx y hy h he).elim
    · exact h
    · exact (hlt y hy x hx h he.symm).elim
  have := card_sdiff_add_card_inter S (block t N)
  omega

theorem block_identity (ht : 1 ≤ t) (hn : N < 8*t) :
    maxCard t N = (base t N).card + best t (block t N) := by
  have he : high t N = block t N := by
    ext
    rw [high_iff hn,mem_block]
  rw [threshold_identity ht (by omega),split_free ht,he,base_card,Nat.add_assoc]

/-- The four possible smallest upper endpoints. -/
theorem first_edge_iff (ht : 1 ≤ t) :
    Admissible t (block t N) ↔ N < firstEdge t := by
  constructor
  · intro ha
    have h1 : N < 16*((t+1)/2) := by
      by_contra hn
      let v := (t+1)/2
      exact ha (8*v) (mem_block.mpr (by unfold v; omega)) (16*v)
        (mem_block.mpr (by unfold v; omega)) (by unfold v; omega) ⟨2, by omega⟩
    have h2 : N < 24*((t+3)/4) := by
      by_contra hn
      let v := (t+3)/4
      exact ha (16*v) (mem_block.mpr (by unfold v; omega)) (24*v)
        (mem_block.mpr (by unfold v; omega)) (by unfold v; omega) ⟨3, by omega⟩
    have h3 : N < 32*((t+5)/6) := by
      by_contra hn
      let v := (t+5)/6
      exact ha (24*v) (mem_block.mpr (by unfold v; omega)) (32*v)
        (mem_block.mpr (by unfold v; omega)) (by unfold v; omega) ⟨4, by omega⟩
    have h4 : N < 40*((t+7)/8) := by
      by_contra hn
      let v := (t+7)/8
      exact ha (32*v) (mem_block.mpr (by unfold v; omega)) (40*v)
        (mem_block.mpr (by unfold v; omega)) (by unfold v; omega) ⟨5, by omega⟩
    unfold firstEdge
    omega
  · intro h x hx y hy hg hd
    rw [mem_block] at hx hy
    obtain ⟨k,hk⟩ := hd
    have hu : k ≤ 4 := by
      have hh : N < 40*((t+7)/8) := by unfold firstEdge at h; omega
      by_contra hn
      have := Nat.mul_le_mul_left (y-x) (show 5 ≤ k by omega)
      omega
    unfold firstEdge at h
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> omega

theorem before (ht : 1 ≤ t) (hn : N < firstDrop t) : maxCard t N = F t N := by
  have hb : N < 8*t := lt_of_lt_of_le hn (min_le_left _ _)
  have he : N < firstEdge t := lt_of_lt_of_le hn (min_le_right _ _)
  have heq : best t (block t N) = (block t N).card :=
    le_antisymm (best_le (fun _ hs _ => card_le_card hs))
      (le_best (Subset.refl _) ((first_edge_iff ht).mpr he))
  rw [block_identity ht hb,heq,base_card,block_card,F]

theorem edge_strict (ht : 1 ≤ t) (hn : firstEdge t ≤ N) : maxCard t N < F t N := by
  have h := block_bound t N
  obtain ⟨S,hs,ha,he⟩ := exists_best t (block t N)
  have heq : S ≠ block t N := by
    rintro rfl
    exact (Nat.not_lt.mpr hn) ((first_edge_iff ht).mp ha)
  have hlt : S.card < (block t N).card := card_lt_card
    ⟨hs,fun hback => heq (Subset.antisymm hs hback)⟩
  rw [base_card,he] at h
  rw [block_card] at hlt
  unfold F
  omega

/-- Consecutive positive integers always conflict at threshold one. -/
theorem one_bound (N : ℕ) : maxCard 1 N ≤ (N+1)/2 := by
  apply best_le
  intro S hs ha
  have hvalid : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := fun _ h => mem_Icc.mp (hs h)
  let f := fun x : ℕ => (x-1)/2
  have hin : ∀ x ∈ S, f x ∈ range ((N+1)/2) := by
    intro x hx
    have := hvalid x hx
    rw [mem_range]
    dsimp [f]
    omega
  have hinj : ∀ x ∈ S, ∀ y ∈ S, x < y → f x ≠ f y := by
    intro x hx y hy h he
    have hx1 := hvalid x hx
    have hy1 := hvalid y hy
    dsimp [f] at he
    have hdiff : y - x = 1 := by omega
    exact ha x hx y hy (by omega) (by rw [hdiff]; exact one_dvd _)
  rw [← card_range ((N+1)/2)]
  refine card_le_card_of_injOn f (fun x hx => hin x hx) ?_
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact (hinj x hx y hy h he).elim
  · exact h
  · exact (hinj y hy x hx h he.symm).elim

theorem after (ht : 1 ≤ t) (hn : firstDrop t ≤ N) : maxCard t N < F t N := by
  by_cases h : firstEdge t ≤ N
  · exact edge_strict ht h
  have h1 : t = 1 := by
    unfold firstDrop at hn
    by_contra ht1
    have he : firstEdge t ≤ 8*t := by unfold firstEdge; omega
    omega
  subst t
  have h3 : 8 ≤ N := by unfold firstDrop at hn; omega
  have hb := one_bound N
  unfold F C
  omega

theorem window_iff (ht : 1 ≤ t) : maxCard t N = F t N ↔ N < firstDrop t :=
  ⟨fun h => by_contra fun hh => (Nat.ne_of_lt (after ht (Nat.le_of_not_gt hh))) h,
   before ht⟩

theorem first_drop_eight (t : ℕ) : 8 ∣ firstDrop t := by
  unfold firstDrop firstEdge
  omega

theorem at_drop (ht : 1 ≤ t) : maxCard t (firstDrop t) + 1 = F t (firstDrop t) := by
  let D := firstDrop t
  have hd : 4*t ≤ D := by unfold D firstDrop firstEdge; omega
  have h8 : 8 ∣ D := first_drop_eight t
  have hm : maxCard t (D-1) ≤ maxCard t D := by
    apply best_le
    intro S hs ha
    apply le_best _ ha
    exact hs.trans (Finset.Icc_subset_Icc (le_refl 1) (by omega))
  have hl : maxCard t (D-1) = F t (D-1) :=
    before ht (show D - 1 < D by omega)
  have he : F t D = F t (D-1) + 1 := by unfold F C; omega
  have hh : maxCard t D < F t D := after ht (le_refl _)
  change maxCard t D + 1 = F t D
  omega

/-- The last exception to the eventual formula is 66. -/
theorem eventual (ht : 67 ≤ t) : firstDrop t = 40*((t+7)/8) := by
  unfold firstDrop firstEdge
  omega

theorem last_exception : firstDrop 66 = 352 ∧ 40*((66+7)/8 : ℕ) = 360 := by decide

example : firstDrop 24 = 120 := by decide
example : firstDrop 90 = 480 := by decide

#print axioms block_bound
#print axioms block_identity
#print axioms before
#print axioms after
#print axioms window_iff
#print axioms first_drop_eight
#print axioms at_drop
#print axioms eventual
#print axioms last_exception

end Thresholds.Window
