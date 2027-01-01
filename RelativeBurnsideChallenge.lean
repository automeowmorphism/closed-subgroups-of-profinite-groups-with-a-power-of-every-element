module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Statements to check with Comparator

MathOverflow question 196154: "Is there a finitely generated profinite group G with a closed
subgroup of infinite index K≤G such that for every g∈G there exists some n∈N for which g^n∈K? Can
G be pro-p, for some prime number p?"

The conclusions of the last two theorems are the negations of the two statements in Google
DeepMind's Formal Conjectures, `FormalConjectures/Mathoverflow/196154.lean`. Both answers are no,
assuming Zelmanov's theorem that torsion profinite groups are locally finite.
As usual for profinite groups, finitely generated means that a finite subset generates a dense
subgroup. We require `n` to be positive, since `n = 0` would make the condition automatic.

The assumed theorem is not proved here. For pro-`p` groups it is due to E. I. Zelmanov, *On
periodic compact groups*, Israel J. Math. 77 (1992), 83–95. The general case follows from this by
J. S. Wilson, *On the structure of compact torsion groups*, Monatsh. Math. 96 (1983), 57–66, which
uses the classification of finite simple groups.
-/

@[expose] public section

universe u

namespace RelativeBurnside

/-- Zelmanov's theorem for a prime `p`: every torsion pro-`p` group is locally finite. A profinite
group is pro-`p` if every open normal subgroup has index a power of `p`. -/
def ZelmanovTheoremProP (p : ℕ) : Prop :=
  ∀ G : ProfiniteGrp.{u}, (∀ U : OpenNormalSubgroup G, ∃ k : ℕ, U.toSubgroup.index = p ^ k) →
    (∀ g : G, IsOfFinOrder g) → ∀ H : Subgroup G, H.FG → Finite H

/-- Zelmanov's theorem for profinite groups: every torsion profinite group is locally finite. -/
def ZelmanovTheorem : Prop :=
  ∀ G : ProfiniteGrp.{u}, (∀ g : G, IsOfFinOrder g) → ∀ H : Subgroup G, H.FG → Finite H

/-- Assuming Zelmanov's theorem, there is no finitely generated profinite group `G` with a closed
subgroup `K` of infinite index such that for every `g ∈ G` there is some `n ≥ 1` with
`g ^ n ∈ K`. -/
theorem not_exists_profinite_power_mem_closed_infinite_index (hZ : ZelmanovTheorem.{0}) :
    ¬ ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G),
      (∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) ∧
      ∃ K : Subgroup G, IsClosed (K : Set G) ∧ ¬ K.FiniteIndex ∧
        ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ K := by
  sorry

/-- Assuming Zelmanov's theorem for pro-`p` groups, such a `G` cannot be a pro-`p` group for a prime
`p`, i.e. a group in which every open normal subgroup has index a power of `p`. -/
theorem not_exists_pro_p_power_mem_closed_infinite_index
    (hZ : ∀ p : ℕ, p.Prime → ZelmanovTheoremProP.{0} p) :
    ¬ ∃ (p : ℕ) (_ : p.Prime) (G : Type) (_ : Group G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G)
      (_ : TotallyDisconnectedSpace G),
      (∀ U : Subgroup G, IsOpen (U : Set G) → U.Normal → ∃ k : ℕ, U.index = p ^ k) ∧
      (∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) ∧
      ∃ K : Subgroup G, IsClosed (K : Set G) ∧ ¬ K.FiniteIndex ∧
        ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ K := by
  sorry

end RelativeBurnside
