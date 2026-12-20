import FreeBlock
import Mathlib.Data.Finset.Sum

/-!
For N < 6t the upper free vertices are multiples of eight. Each forbidden
pair there is of type A = (32k,40k) or type B = (24d,32d). The indices
below count one omission per A edge, isolated B edge and isolated BAB path.
-/

namespace Thresholds
open Finset
open scoped Classical

variable {t x y z u d k j N : ℕ}

def edgeA (t N k : ℕ) : Prop := t ≤ 8*k ∧ 40*k ≤ N
def edgeB (t N d : ℕ) : Prop := t ≤ 6*d ∧ 32*d ≤ N
def excluded (d : ℕ) : Prop := ¬4 ∣ d ∧ ¬5 ∣ d
def singleB (t N d : ℕ) : Prop := edgeB t N d ∧ excluded d
def tripleB (t N j : ℕ) : Prop := (t ≤ 90*j ∧ 512*j ≤ N) ∧ excluded j

/-- Count integers in [⌈t/a⌉, ⌊N/b⌋], optionally excluding multiples of 4 and 5. -/
def interval (t N a b : ℕ) : Finset ℕ := Icc ((t + (a - 1)) / a) (N / b)
noncomputable def good (t N a b : ℕ) : Finset ℕ := (interval t N a b).filter excluded

abbrev Idx := ℕ ⊕ ℕ ⊕ ℕ

noncomputable def indices (t N : ℕ) : Finset Idx :=
  (interval t N 8 40).disjSum ((good t N 6 32).disjSum (good t N 90 512))

theorem mem_A : Sum.inl k ∈ indices t N ↔ edgeA t N k := by
  simp only [indices, inl_mem_disjSum, interval, mem_Icc, edgeA]
  omega

theorem mem_B : Sum.inr (Sum.inl d) ∈ indices t N ↔ singleB t N d := by
  simp only [indices, inr_mem_disjSum, inl_mem_disjSum, good, interval,
    mem_filter, mem_Icc, singleB, edgeB, excluded]
  omega

theorem mem_triple : Sum.inr (Sum.inr j) ∈ indices t N ↔ tripleB t N j := by
  simp only [indices, inr_mem_disjSum, good, interval, mem_filter, mem_Icc,
    tripleB, excluded]
  omega

theorem high_card (hb : N < 6*t) :
    (high t N).card = (interval t N 2 8).card := by
  have he : high t N = (interval t N 2 8).image (fun i => 8 * i) := by
    ext x
    rw [high_iff (by omega : N < 8*t), mem_image]
    unfold interval
    constructor
    · intro h
      exact ⟨x / 8, mem_Icc.mpr (by omega), by omega⟩
    · rintro ⟨i, hi, h⟩
      rw [mem_Icc] at hi
      omega
  rw [he, card_image_of_injOn]
  intro a _ b _ hab
  dsimp at hab
  omega

def upperEdge (t N x y : ℕ) : Prop :=
  (∃ k, edgeA t N k ∧ x = 32*k ∧ y = 40*k) ∨
  (∃ d, edgeB t N d ∧ x = 24*d ∧ y = 32*d)

theorem upper_classify (hb : N < 6*t) (hx : x ∈ high t N) (hy : y ∈ high t N)
    (hgap : t ≤ y - x) (hdiv : (y - x) ∣ y) : upperEdge t N x y := by
  rw [high_iff (by omega : N < 8*t)] at hx hy
  obtain ⟨q,hq⟩ := hdiv
  have h1 : 4 ≤ q := by
    by_contra hn
    have := Nat.mul_le_mul_left (y-x) (show q ≤ 3 by omega)
    omega
  have h2 : q ≤ 5 := by
    by_contra hn
    have := Nat.mul_le_mul_left (y-x) (show 6 ≤ q by omega)
    omega
  rcases (show q = 4 ∨ q = 5 by omega) with rfl | rfl
  · exact .inr ⟨(y-x)/8, ⟨by omega,by omega⟩, by omega, by omega⟩
  · exact .inl ⟨(y-x)/8, ⟨by omega,by omega⟩, by omega, by omega⟩

theorem upper_properties (hb : N < 6*t) (h : upperEdge t N x y) :
    x ∈ high t N ∧ y ∈ high t N ∧ x < 5*t ∧ 5*t ≤ y ∧
    t ≤ y-x ∧ (y-x) ∣ y := by
  rw [high_iff (by omega : N < 8*t), high_iff (by omega : N < 8*t)]
  rcases h with ⟨k,⟨h1,h2⟩,rfl,rfl⟩ | ⟨d,⟨h1,h2⟩,rfl,rfl⟩
  · exact ⟨by omega,by omega,by omega,by omega,by omega,⟨5,by omega⟩⟩
  · exact ⟨by omega,by omega,by omega,by omega,by omega,⟨4,by omega⟩⟩

end Thresholds
