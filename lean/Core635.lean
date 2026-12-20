/-
Definitions of Admissible and maxCard adapted from Formal Conjectures.
Copyright 2026 The Formal Conjectures Authors. Licensed under Apache-2.0.
The namespace, predicate name and imports have changed. See NOTICE and LICENSE.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic

/-!
A sharp range for the odd-vertex argument in Erdős Problem 635.

The first two definitions follow the statement in Google DeepMind's Formal
Conjectures (ErdosProblems/635.lean, Apache 2.0).  The proof is independent.
Every variable of type ℕ denotes a natural number, including zero.
-/

namespace Thresholds
open Finset
open scoped Classical

def Admissible (t : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, t ≤ b - a → ¬ (b - a) ∣ b

noncomputable def maxCard (t N : ℕ) : ℕ :=
  ((Icc 1 N).powerset.filter (Admissible t)).sup Finset.card

/-- An even integer whose odd divisors are all strictly below the threshold. -/
def Free (t x : ℕ) : Prop :=
  x % 2 = 0 ∧ ∀ d : ℕ, d % 2 = 1 → d ∣ x → d < t

noncomputable def freeSet (t N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (Free t)

noncomputable def best (t : ℕ) (F : Finset ℕ) : ℕ :=
  (F.powerset.filter (Admissible t)).sup Finset.card

def odds (N : ℕ) : Finset ℕ := (Icc 1 N).filter fun n => n % 2 = 1

variable {t x y z u d N : ℕ} {S A F : Finset ℕ}

theorem mem_odds : x ∈ odds N ↔ 1 ≤ x ∧ x ≤ N ∧ x % 2 = 1 := by
  simp only [odds, mem_filter, mem_Icc, and_assoc]

theorem odds_card (N : ℕ) : (odds N).card = (N + 1) / 2 := by
  have he : odds N = (range ((N + 1) / 2)).image (fun i => 2 * i + 1) := by
    ext x
    rw [mem_odds, mem_image]
    constructor
    · intro h
      exact ⟨x / 2, mem_range.mpr (by omega), by omega⟩
    · rintro ⟨i, hi, h⟩
      rw [mem_range] at hi
      omega
  rw [he, card_image_of_injOn, card_range]
  intro a _ b _ hab
  dsimp at hab
  omega

theorem le_best (hs : S ⊆ F) (ha : Admissible t S) : S.card ≤ best t F :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hs, ha⟩)

theorem best_le {b : ℕ} (h : ∀ S ⊆ F, Admissible t S → S.card ≤ b) :
    best t F ≤ b := by
  apply Finset.sup_le
  intro S hs
  obtain ⟨hf,ha⟩ := mem_filter.mp hs
  exact h S (mem_powerset.mp hf) ha

theorem exists_best (t : ℕ) (F : Finset ℕ) :
    ∃ S ⊆ F, Admissible t S ∧ best t F = S.card := by
  have ne : (F.powerset.filter (Admissible t)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Admissible]⟩⟩
  obtain ⟨S,hS,he⟩ := exists_mem_eq_sup _ ne Finset.card
  exact ⟨S, mem_powerset.mp (mem_filter.mp hS).1, (mem_filter.mp hS).2, he⟩

theorem Admissible.subset (ha : Admissible t A) (hs : S ⊆ A) : Admissible t S :=
  fun a h b k => ha a (hs h) b (hs k)

theorem odd_dvd_two (hd : d % 2 = 1) (hm : d ∣ 2 * x) : d ∣ x :=
  (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd)).dvd_of_dvd_mul_left hm

theorem odd_not_adjacent (ht : 1 ≤ t) (ha : x % 2 = 1 ∨ Free t x)
    (hb : y % 2 = 1 ∨ Free t y) (ho : x % 2 = 1 ∨ y % 2 = 1)
    (hgap : t ≤ y - x) (hdiv : (y - x) ∣ y) : False := by
  have hd : (y - x) ∣ x := by
    have h := Nat.dvd_sub hdiv (dvd_refl (y - x))
    rwa [show y - (y - x) = x by omega] at h
  have hodd : (y - x) % 2 = 1 := by
    by_contra hn
    have he : 2 ∣ y - x := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h1 := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans he hd)
    have h2 := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans he hdiv)
    omega
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · omega
    · exact (Nat.not_lt_of_ge hgap) (hb.2 _ hodd hdiv)
  · exact (Nat.not_lt_of_ge hgap) (ha.2 _ hodd hd)

theorem with_odds (ht : 1 ≤ t) (hs : S ⊆ freeSet t N) (ha : Admissible t S) :
    Admissible t (odds N ∪ S) := by
  intro a h b k hgap hdiv
  rcases mem_union.mp h with h | h <;> rcases mem_union.mp k with k | k
  · exact odd_not_adjacent ht (.inl (mem_odds.mp h).2.2) (.inl (mem_odds.mp k).2.2)
      (.inl (mem_odds.mp h).2.2) hgap hdiv
  · exact odd_not_adjacent ht (.inl (mem_odds.mp h).2.2) (.inr (mem_filter.mp (hs k)).2)
      (.inl (mem_odds.mp h).2.2) hgap hdiv
  · exact odd_not_adjacent ht (.inr (mem_filter.mp (hs h)).2) (.inl (mem_odds.mp k).2.2)
      (.inr (mem_odds.mp k).2.2) hgap hdiv
  · exact ha a h b k hgap hdiv

theorem lower (ht : 1 ≤ t) (N : ℕ) :
    (N + 1) / 2 + best t (freeSet t N) ≤ maxCard t N := by
  obtain ⟨S,hs,ha,he⟩ := exists_best t (freeSet t N)
  have hdis : Disjoint (odds N) S := by
    apply disjoint_left.mpr
    intro x h k
    have hx := (mem_odds.mp h).2.2
    have hy := (mem_filter.mp (hs k)).2.1
    omega
  have hb : odds N ∪ S ⊆ Icc 1 N :=
    union_subset (filter_subset _ _) (hs.trans (filter_subset _ _))
  rw [he, ← odds_card, ← card_union_of_disjoint hdis]
  exact le_best hb (with_odds ht hs ha)

end Thresholds
