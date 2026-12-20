import Sharp635

/-!
The low block of the free even set has a simple optimum for every
positive threshold. A middle vertex is paired with its half.
-/

namespace Thresholds
open Finset
open scoped Classical

variable {t x y z u d N : ℕ} {S A F : Finset ℕ}

def low (t N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun x => x % 2 = 0 ∧ x < 2*t

noncomputable def high (t N : ℕ) : Finset ℕ :=
  (freeSet t N).filter fun x => 4*t ≤ x

theorem mem_low : x ∈ low t N ↔ 1 ≤ x ∧ x ≤ N ∧ x % 2 = 0 ∧ x < 2*t := by
  simp only [low, mem_filter, mem_Icc, and_assoc]

theorem mem_high : x ∈ high t N ↔ 1 ≤ x ∧ x ≤ N ∧ Free t x ∧ 4*t ≤ x := by
  simp only [high, freeSet, mem_filter, mem_Icc, and_assoc]

theorem low_card (t N : ℕ) : (low t N).card = min (N / 2) (t - 1) := by
  have he : low t N = (Icc 1 (min (N / 2) (t - 1))).image (fun i => 2 * i) := by
    ext x
    rw [mem_low, mem_image]
    constructor
    · intro h
      exact ⟨x / 2, mem_Icc.mpr (by omega), by omega⟩
    · rintro ⟨i, hi, h⟩
      rw [mem_Icc] at hi
      omega
  rw [he, card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  intro a _ b _ hab
  dsimp at hab
  omega

theorem low_free (t N : ℕ) : low t N ⊆ freeSet t N := by
  intro x hx
  obtain ⟨lo,hi,he,hb⟩ := mem_low.mp hx
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩, he, ?_⟩
  intro d hd hdx
  rw [show x = 2*(x/2) by omega] at hdx
  have := Nat.le_of_dvd (by omega) (odd_dvd_two hd hdx)
  omega

theorem middle_even (hf : Free t x) (hb : 2*t ≤ x) : x / 2 % 2 = 0 := by
  have he := hf.1
  by_contra hn
  have := hf.2 (x/2) (by omega) ⟨2, by omega⟩
  omega

theorem edge_bounds (hx : 1 ≤ x) (ht : 1 ≤ t) (hgap : t ≤ y - x)
    (hdiv : (y - x) ∣ y) : 2*t ≤ y ∧ y ≤ 2*x := by
  have hd : (y-x) ∣ x := by
    have := Nat.dvd_sub hdiv (dvd_refl (y-x))
    rwa [show y - (y-x) = x by omega] at this
  have := Nat.le_of_dvd hx hd
  omega

theorem lower_high (ht : 1 ≤ t) (N : ℕ) :
    (low t N).card + best t (high t N) ≤ best t (freeSet t N) := by
  obtain ⟨S,hs,ha,he⟩ := exists_best t (high t N)
  have lo : ∀ x ∈ low t N, 1 ≤ x ∧ x < 2*t :=
    fun x hx => ⟨(mem_low.mp hx).1, (mem_low.mp hx).2.2.2⟩
  have hi : ∀ x ∈ S, 1 ≤ x ∧ 4*t ≤ x :=
    fun x hx => ⟨(mem_high.mp (hs hx)).1, (mem_high.mp (hs hx)).2.2.2⟩
  have hdis : Disjoint (low t N) S := by
    apply disjoint_left.mpr
    intro x h k
    have := lo x h
    have := hi x k
    omega
  rw [he, ← card_union_of_disjoint hdis]
  apply le_best (union_subset (low_free t N) (hs.trans (filter_subset _ _)))
  intro a h b k hgap hdiv
  rcases mem_union.mp h with h | h <;> rcases mem_union.mp k with k | k
  · have := edge_bounds (lo a h).1 ht hgap hdiv
    have := lo b k
    omega
  · have := edge_bounds (lo a h).1 ht hgap hdiv
    have := hi b k
    have := lo a h
    omega
  · have := lo b k
    have := hi a h
    omega
  · exact ha a h b k hgap hdiv

theorem low_middle_bound (hs : S ⊆ freeSet t N) (ha : Admissible t S)
    (hb : ∀ x ∈ S, x < 4*t) : S.card ≤ (low t N).card := by
  let f := fun x => if x < 2*t then x else x/2
  have valid : ∀ x ∈ S, f x ∈ low t N := by
    intro x hx
    obtain ⟨hI,hf⟩ := mem_filter.mp (hs hx)
    obtain ⟨lo,hi⟩ := mem_Icc.mp hI
    have he := hf.1
    have := hb x hx
    rw [mem_low]
    dsimp [f]
    split
    · omega
    · have := middle_even hf (by omega)
      omega
  have inj : ∀ x ∈ S, ∀ y ∈ S, x < y → f x ≠ f y := by
    intro x hx y hy hlt heq
    have hx2 := (mem_filter.mp (hs hx)).2.1
    have hy2 := (mem_filter.mp (hs hy)).2.1
    dsimp [f] at heq
    split at heq <;> split at heq <;> try omega
    exact ha x hx y hy (by omega) ⟨2, by omega⟩
  refine card_le_card_of_injOn f (fun x hx => valid x hx) ?_
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact (inj x hx y hy h he).elim
  · exact h
  · exact (inj y hy x hx h he.symm).elim

theorem split_free (ht : 1 ≤ t) (N : ℕ) :
    best t (freeSet t N) = min (N / 2) (t - 1) + best t (high t N) := by
  rw [← low_card]
  refine le_antisymm ?_ (lower_high ht N)
  apply best_le
  intro S hs ha
  have h1 := le_best (filter_subset_filter (fun x => 4*t ≤ x) hs)
    (ha.subset (filter_subset _ _))
  have h2 := low_middle_bound ((filter_subset (fun x => ¬4*t ≤ x) S).trans hs)
    (ha.subset (filter_subset _ _)) (fun _ hx => Nat.lt_of_not_ge (mem_filter.mp hx).2)
  have h3 := card_filter_add_card_filter_not (s := S) (fun x => 4*t ≤ x)
  unfold high
  omega

theorem high_iff (hb : N < 8*t) :
    x ∈ high t N ↔ 4*t ≤ x ∧ x ≤ N ∧ 8 ∣ x := by
  rw [mem_high]
  constructor
  · rintro ⟨_,hi,hf,hlo⟩
    have := middle_even hf (by omega)
    have := hf.1
    refine ⟨hlo,hi,?_⟩
    by_contra hn
    have := hf.2 (x/4) (by omega) ⟨4, by omega⟩
    omega
  · rintro ⟨hlo,hi,he⟩
    refine ⟨by omega,hi,⟨by omega,?_⟩,hlo⟩
    intro d hd hdx
    rw [show x = 2*(2*(2*(x/8))) by omega] at hdx
    have := Nat.le_of_dvd (by omega) (odd_dvd_two hd (odd_dvd_two hd (odd_dvd_two hd hdx)))
    omega

end Thresholds
