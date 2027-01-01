module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import RelativeBurnside.Main
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup

/-!
# Closed subgroups of profinite groups that contain a power of every element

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

open TauCeti

namespace RelativeBurnside

/-- Zelmanov's theorem for a prime `p`: every torsion pro-`p` group is locally finite. A profinite
group is pro-`p` if every open normal subgroup has index a power of `p`. -/
def ZelmanovTheoremProP (p : ℕ) : Prop :=
  ∀ G : ProfiniteGrp.{u}, (∀ U : OpenNormalSubgroup G, ∃ k : ℕ, U.toSubgroup.index = p ^ k) →
    (∀ g : G, IsOfFinOrder g) → ∀ H : Subgroup G, H.FG → Finite H

/-- Zelmanov's theorem for profinite groups: every torsion profinite group is locally finite. -/
def ZelmanovTheorem : Prop :=
  ∀ G : ProfiniteGrp.{u}, (∀ g : G, IsOfFinOrder g) → ∀ H : Subgroup G, H.FG → Finite H

/-- Torsion sections of `G` are finite if `G` is finitely generated and torsion sections of `G`
are locally finite. -/
theorem torsionFinite_of_locallyFinite {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (hG : IsTopologicallyFinitelyGenerated G)
    (h : ∀ U : Subgroup G, IsOpen (U : Set G) → ∀ (N : Subgroup U) [N.Normal],
      IsClosed (N : Set U) → (∀ x : U ⧸ N, IsOfFinOrder x) →
        ∀ H : Subgroup (U ⧸ N), H.FG → Finite H) : TorsionFinite G := by
  intro U N hU hN hpow
  have hNn : (N.subgroupOf U).Normal := ⟨fun n hn g ↦ hN.conj_mem g g.2 n hn⟩
  have hNc : IsClosed (N.subgroupOf U : Set U) := hN.isClosed.preimage continuous_subtype_val
  obtain ⟨s, hs⟩ := isTopologicallyFinitelyGenerated_iff.mp
    ((hG.of_openSubgroup ⟨U, hU⟩).quotient (N.subgroupOf U))
  have hfin := h U hU (N.subgroupOf U) hNc (fun x ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n, hn, hgn⟩ := hpow g g.2
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, (QuotientGroup.eq_one_iff (g ^ n)).mpr hgn⟩)
    (Subgroup.closure s) ((Subgroup.fg_iff _).mpr ⟨s, rfl, s.finite_toSet⟩)
  have hc : IsClosed (Subgroup.closure (s : Set (U ⧸ N.subgroupOf U)) : Set (U ⧸ N.subgroupOf U)) :=
    (Set.toFinite _).isClosed
  have htop : Subgroup.closure (s : Set (U ⧸ N.subgroupOf U)) = ⊤ :=
    top_le_iff.mp (hs ▸ Subgroup.topologicalClosure_minimal _ le_rfl hc)
  rw [htop] at hfin
  have : Finite (U ⧸ N.subgroupOf U) := Finite.of_equiv _ Subgroup.topEquiv.toEquiv
  exact Subgroup.index_ne_zero_of_finite

/-- Assuming Zelmanov's theorem: let `G` be a finitely generated profinite group and `K` a closed
subgroup of `G`. If for every `g` in `G` there is a positive integer `n` with `g ^ n` in `K`, then
`K` has finite index. -/
theorem finiteIndex_of_forall_exists_pow_mem (hZ : ZelmanovTheorem.{u}) (G : ProfiniteGrp.{u})
    (hG : IsTopologicallyFinitelyGenerated G) (K : ClosedSubgroup G)
    (hK : ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ K) : K.toSubgroup.FiniteIndex := by
  refine ⟨(torsionFinite_of_locallyFinite hG fun U hU N _ _ htors ↦
    ?_).index_ne_zero_of_forall_pow_mem K.isClosed' hK⟩
  have : CompactSpace U :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hU).isCompact
  exact hZ (.of (U ⧸ N)) htors

/-- The same for a pro-`p` group, assuming Zelmanov's theorem only for pro-`p` groups. -/
theorem finiteIndex_of_forall_exists_pow_mem_of_isProP (p : Nat.Primes)
    (hZ : ZelmanovTheoremProP.{u} p) (G : ProfiniteGrp.{u})
    (hG : IsTopologicallyFinitelyGenerated G) (hp : IsProP p G) (K : ClosedSubgroup G)
    (hK : ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ K) : K.toSubgroup.FiniteIndex := by
  refine ⟨(torsionFinite_of_locallyFinite hG fun U hU N _ _ htors ↦
    ?_).index_ne_zero_of_forall_pow_mem K.isClosed' hK⟩
  have : CompactSpace U :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hU).isCompact
  refine hZ (.of (U ⧸ N)) (fun V ↦ ?_) htors
  have := Fact.mk p.2
  have : Finite ((U ⧸ N) ⧸ V.toSubgroup) := V.toSubgroup.quotient_finite_of_isOpen V.isOpen'
  exact IsPGroup.iff_card.mp (isProP_iff.mp ((hp.subgroup U).quotient N) V)

/-- Assuming Zelmanov's theorem, there is no finitely generated profinite group `G` with a closed
subgroup `K` of infinite index such that for every `g ∈ G` there is some `n ≥ 1` with
`g ^ n ∈ K`. -/
theorem not_exists_profinite_power_mem_closed_infinite_index (hZ : ZelmanovTheorem.{0}) :
    ¬ ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G),
      (∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) ∧
      ∃ K : Subgroup G, IsClosed (K : Set G) ∧ ¬ K.FiniteIndex ∧
        ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ K := by
  rintro ⟨G, _, _, _, _, _, _, hG, K, hKc, hinf, hK⟩
  exact hinf (finiteIndex_of_forall_exists_pow_mem hZ (.of G)
    (isTopologicallyFinitelyGenerated_iff.mpr hG) ⟨K, hKc⟩ hK)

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
  rintro ⟨p, hp, G, _, _, _, _, _, _, hpG, hG, K, hKc, hinf, hK⟩
  refine hinf (finiteIndex_of_forall_exists_pow_mem_of_isProP ⟨p, hp⟩ (hZ p hp) (.of G)
    (isTopologicallyFinitelyGenerated_iff.mpr hG) (isProP_iff.mpr fun U ↦ ?_) ⟨K, hKc⟩ hK)
  obtain ⟨k, hk⟩ := hpG U.toSubgroup U.isOpen' U.isNormal'
  exact IsPGroup.of_card hk

end RelativeBurnside
