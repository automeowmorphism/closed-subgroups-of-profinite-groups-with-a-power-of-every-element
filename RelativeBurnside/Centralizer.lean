module

public import RelativeBurnside.VirtuallyNormal

/-! # Centralizers of virtually normal subgroups -/

@[expose] public section

open Pointwise

namespace RelativeBurnside

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mem_conj_smul {g x : G} {H : Subgroup G} :
    x ∈ MulAut.conj g • H ↔ g⁻¹ * x * g ∈ H := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv]

namespace IsClosedNormalIn

variable {H J : Subgroup G} {N : OpenNormalSubgroup G}

omit [IsTopologicalGroup G] in
theorem inf {U : Subgroup G} (hH : IsClosedNormalIn H U) (hJ : IsClosedNormalIn J U) :
    IsClosedNormalIn (H ⊓ J) U :=
  ⟨hH.isClosed.inter hJ.isClosed, inf_le_left.trans hH.le,
    fun u hu h hh ↦ ⟨hH.conj_mem u hu h hh.1, hJ.conj_mem u hu h hh.2⟩⟩

theorem inf_openNormal (hH : IsClosedNormalIn H N.toSubgroup) (Q : OpenNormalSubgroup G) :
    IsClosedNormalIn (H ⊓ Q.toSubgroup) N.toSubgroup :=
  ⟨hH.isClosed.inter (Subgroup.isClosed_of_isOpen _ Q.isOpen'), inf_le_left.trans hH.le,
    fun u hu h hh ↦ ⟨hH.conj_mem u hu h hh.1, Q.isNormal'.conj_mem h hh.2 u⟩⟩

/-- Restricting to a smaller open normal subgroup. -/
theorem inf_inf (hH : IsClosedNormalIn H N.toSubgroup) (Q : OpenNormalSubgroup G) :
    IsClosedNormalIn (H ⊓ Q.toSubgroup) (N ⊓ Q).toSubgroup :=
  ⟨(hH.inf_openNormal Q).isClosed, inf_le_inf_right _ hH.le,
    fun u hu ↦ (hH.inf_openNormal Q).conj_mem u hu.1⟩

theorem centralizer [T2Space G] (hH : IsClosedNormalIn H N.toSubgroup) :
    IsClosedNormalIn (N.toSubgroup ⊓ Subgroup.centralizer (H : Set G)) N.toSubgroup := by
  refine ⟨(Subgroup.isClosed_of_isOpen _ N.isOpen').inter (Set.isClosed_centralizer _),
    inf_le_left, fun u hu c hc ↦ ⟨N.isNormal'.conj_mem c hc.1 u,
      Subgroup.mem_centralizer_iff.mpr fun h hh ↦ ?_⟩⟩
  have h1 := Subgroup.mem_centralizer_iff.mp hc.2 _
    (hH.conj_mem u⁻¹ (N.toSubgroup.inv_mem hu) h hh)
  calc h * (u * c * u⁻¹) = u * (u⁻¹ * h * u⁻¹⁻¹ * c) * u⁻¹ := by group
    _ = _ := by rw [h1]; group

theorem conj_smul (hH : IsClosedNormalIn H N.toSubgroup) (g : G) :
    IsClosedNormalIn (MulAut.conj g • H) N.toSubgroup := by
  refine ⟨?_, fun x hx ↦ ?_, fun u hu x hx ↦ ?_⟩
  · have : ((MulAut.conj g • H : Subgroup G) : Set G) = (fun x ↦ g⁻¹ * x * g) ⁻¹' H := by
      ext x; exact mem_conj_smul
    rw [this]
    exact hH.isClosed.preimage (by fun_prop)
  · have h1 := N.isNormal'.conj_mem _ (hH.le (mem_conj_smul.mp hx)) g
    simpa [mul_assoc] using h1
  · rw [mem_conj_smul] at hx ⊢
    have h1 := hH.conj_mem (g⁻¹ * u * g) (by
      simpa using N.isNormal'.conj_mem u hu g⁻¹) _ hx
    convert h1 using 1
    group

end IsClosedNormalIn

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

namespace MinimalCounterexample

variable {K : Subgroup G} (hG : MinimalCounterexample K)
include hG

/-- An abelian subgroup that is closed and normal in an open normal subgroup is trivial. -/
theorem eq_bot_of_abelian_of_isClosedNormalIn {H : Subgroup G} {N : OpenNormalSubgroup G}
    (hH : IsClosedNormalIn H N.toSubgroup) (hcomm : ∀ a ∈ H, ∀ b ∈ H, Commute a b) :
    H = ⊥ := by
  by_contra hne
  have hNn := N.isNormal'
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen'
  /- Intersections of conjugates of `H`. -/
  let S (t : Set (G ⧸ N.toSubgroup)) : Subgroup G :=
    ⨅ (g : G) (_ : (g : G ⧸ N.toSubgroup) ∈ t), MulAut.conj g • H
  have hS {t x} : x ∈ S t ↔ ∀ g : G, (g : G ⧸ N.toSubgroup) ∈ t → g⁻¹ * x * g ∈ H := by
    simp only [S, Subgroup.mem_iInf, mem_conj_smul]
  obtain ⟨t, ⟨ht0, ht⟩, hmax⟩ := (Set.toFinite
    {t : Set (G ⧸ N.toSubgroup) | t.Nonempty ∧ S t ≠ ⊥}).exists_maximal ⟨{((1 : G) : G ⧸ _)}, by
      refine ⟨Set.singleton_nonempty _, fun h ↦ hne (eq_bot_iff.mpr (h ▸ fun x hx ↦ ?_))⟩
      refine hS.mpr fun g hg ↦ ?_
      have hgN : g⁻¹ * 1 ∈ N.toSubgroup := QuotientGroup.eq.mp hg
      rw [mul_one] at hgN
      simpa using hH.conj_mem _ hgN x hx⟩
  set B := S t with hB
  have hBN : IsClosedNormalIn B N.toSubgroup := by
    obtain ⟨g, hg⟩ := ht0
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    refine ⟨?_, fun x hx ↦ ?_, fun u hu x hx ↦ hS.mpr fun g hg ↦ ?_⟩
    · simp only [hB, S, Subgroup.coe_iInf]
      exact isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦ (hH.conj_smul g).isClosed
    · exact (hH.conj_smul g).le (mem_conj_smul.mpr (hS.mp hx g hg))
    · exact mem_conj_smul.mp ((hH.conj_smul g).conj_mem u hu x (mem_conj_smul.mpr (hS.mp hx g hg)))
  have hBcomm : ∀ a ∈ B, ∀ b ∈ B, Commute a b := by
    obtain ⟨g, hg⟩ := ht0
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    intro a ha b hb
    have h1 := hcomm _ (hS.mp ha g hg) _ (hS.mp hb g hg)
    have h2 := h1.map (MulAut.conj g).toMonoidHom
    simpa [mul_assoc] using h2
  /- `B` commutes with all its conjugates. -/
  have key (g : G) : ∀ a ∈ B, ∀ b ∈ B, Commute a (g * b * g⁻¹) := by
    intro a ha b hb
    by_cases hx : ∃ x ∈ B, g⁻¹ * x * g ∈ B ∧ x ≠ 1
    · obtain ⟨x, hx, hxg, hx1⟩ := hx
      have hsub : t ∪ g • t ⊆ t := hmax ⟨ht0.mono Set.subset_union_left, fun h ↦ hx1 (by
        rw [← Subgroup.mem_bot, ← h]
        refine hS.mpr fun h hh ↦ ?_
        rcases hh with hh | hh
        · exact hS.mp hx h hh
        · have h1 := hS.mp hxg (g⁻¹ * h) (Set.mem_smul_set_iff_inv_smul_mem.mp hh)
          simpa [mul_assoc] using h1)⟩ Set.subset_union_left
      have h1 : g⁻¹ * a * g ∈ B := hS.mpr fun h hh ↦ by
        have h2 := hS.mp ha (g * h) (hsub (Or.inr (Set.smul_mem_smul_set hh)))
        simpa [mul_assoc] using h2
      have h2 := (hBcomm _ h1 _ hb).map (MulAut.conj g).toMonoidHom
      simpa [mul_assoc] using h2
    · push Not at hx
      have hw : a * (g * b * g⁻¹) * a⁻¹ * (g * b * g⁻¹)⁻¹ = 1 := by
        refine hx _ ?_ ?_
        · have h1 := hBN.conj_mem _ (hNn.conj_mem _ (hBN.le hb) g) _ (B.inv_mem ha)
          have h2 := B.mul_mem ha h1
          simpa [mul_assoc] using h2
        · have h1 := hBN.conj_mem (g⁻¹ * a * g)
            (by simpa using hNn.conj_mem _ (hBN.le ha) g⁻¹) _ hb
          have h2 := B.mul_mem h1 (B.inv_mem hb)
          simpa [mul_assoc] using h2
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hw
      exact hw
  set X := Group.conjugatesOfSet (B : Set G)
  have hX : X ⊆ Subgroup.centralizer X := by
    intro x hx
    refine Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_
    obtain ⟨a, ha, h⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨c, rfl⟩ := isConj_iff.mp h
    obtain ⟨b, hb, h⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain ⟨d, rfl⟩ := isConj_iff.mp h
    have h1 := (key (c⁻¹ * d) a ha b hb).map (MulAut.conj c).toMonoidHom
    refine Commute.symm (?_ : Commute _ _)
    simpa [mul_assoc] using h1
  set M := (Subgroup.normalClosure (B : Set G)).topologicalClosure
  have hXM : X ⊆ M := Subgroup.subset_closure.trans (Subgroup.le_topologicalClosure _)
  have hM1 : M ≤ Subgroup.centralizer X :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr hX)
      (Set.isClosed_centralizer _)
  have hM2 : M ≤ Subgroup.centralizer (M : Set G) :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr fun x hx ↦
      Subgroup.mem_centralizer_iff.mpr fun m hm ↦
        (Subgroup.mem_centralizer_iff.mp (hM1 hm) x hx).symm) (Set.isClosed_centralizer _)
  have hM : M = ⊥ := hG.eq_bot_of_abelian (Subgroup.is_normal_topologicalClosure _)
    (Subgroup.isClosed_topologicalClosure _) fun a ha b hb ↦
      Subgroup.mem_centralizer_iff.mp (hM2 hb) a ha
  exact ht (eq_bot_iff.mpr (hM ▸ (Subgroup.subset_normalClosure.trans
    (Subgroup.le_topologicalClosure _) : (B : Set G) ⊆ M)))

/-- Two closed normal subgroups of `N` meet trivially exactly when they commute. -/
theorem inf_eq_bot_iff {H J : Subgroup G} {N : OpenNormalSubgroup G}
    (hH : IsClosedNormalIn H N.toSubgroup) (hJ : IsClosedNormalIn J N.toSubgroup) :
    H ⊓ J = ⊥ ↔ J ≤ Subgroup.centralizer (H : Set G) := by
  refine ⟨fun h j hj ↦ Subgroup.mem_centralizer_iff.mpr fun x hx ↦ ?_, fun h ↦
    hG.eq_bot_of_abelian_of_isClosedNormalIn (hH.inf hJ) fun a ha b hb ↦
      Subgroup.mem_centralizer_iff.mp (h hb.2) a ha.1⟩
  have h1 : x * j * x⁻¹ * j⁻¹ ∈ H ⊓ J := by
    refine ⟨?_, J.mul_mem (hJ.conj_mem x (hH.le hx) j hj) (J.inv_mem hj)⟩
    have := H.mul_mem hx (hH.conj_mem j (hJ.le hj) _ (H.inv_mem hx))
    simpa [mul_assoc] using this
  rw [h, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
  exact h1

/-- An element of `N` that centralizes an open subgroup of `H` centralizes `H`. -/
theorem mem_centralizer_of_inf {H : Subgroup G} {N : OpenNormalSubgroup G}
    (hH : IsClosedNormalIn H N.toSubgroup) (Q : OpenNormalSubgroup G) {c : G}
    (hc : c ∈ N.toSubgroup)
    (h : c ∈ Subgroup.centralizer ((H ⊓ Q.toSubgroup : Subgroup G) : Set G)) :
    c ∈ Subgroup.centralizer (H : Set G) := by
  have hHQ := hH.inf_openNormal Q
  have hJ := hHQ.centralizer
  refine (hG.inf_eq_bot_iff hH hJ).mp ?_ ⟨hc, h⟩
  by_contra hne
  refine hG.inf_ne_bot (hH.inf hJ) hne Q (eq_bot_iff.mpr ?_)
  rw [← (hG.inf_eq_bot_iff hHQ hJ).mpr inf_le_right]
  exact fun x hx ↦ ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩

end MinimalCounterexample

/-- The largest subgroup of `K ⊓ N` that is normal in `N`. -/
def coreIn (K N : Subgroup G) : Subgroup G where
  carrier := {g | g ∈ N ∧ ∀ x ∈ N, x * g * x⁻¹ ∈ K}
  one_mem' := ⟨N.one_mem, fun x _ ↦ by simp⟩
  mul_mem' := fun {a b} ha hb ↦ ⟨N.mul_mem ha.1 hb.1, fun x hx ↦ by
    simpa [mul_assoc] using K.mul_mem (ha.2 x hx) (hb.2 x hx)⟩
  inv_mem' := fun {a} ha ↦ ⟨N.inv_mem ha.1, fun x hx ↦ by
    simpa [mul_assoc] using K.inv_mem (ha.2 x hx)⟩

namespace MinimalCounterexample

variable {K : Subgroup G}

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem isClosedNormalIn_coreIn (hK : IsClosed (K : Set G)) (N : OpenNormalSubgroup G) :
    IsClosedNormalIn (coreIn K N.toSubgroup) N.toSubgroup := by
  refine ⟨?_, fun x hx ↦ hx.1, fun u hu h hh ↦
    ⟨N.isNormal'.conj_mem h hh.1 u, fun x hx ↦ ?_⟩⟩
  · have : (coreIn K N.toSubgroup : Set G) =
        (N : Set G) ∩ ⋂ x ∈ N.toSubgroup, (fun g ↦ x * g * x⁻¹) ⁻¹' K := by
      ext g
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      exact Iff.rfl
    rw [this]
    exact (Subgroup.isClosed_of_isOpen _ N.isOpen').inter
      (isClosed_biInter fun x _ ↦ hK.preimage (by fun_prop))
  · simpa [mul_assoc] using hh.2 (x * u) (N.toSubgroup.mul_mem hx hu)

variable (hG : MinimalCounterexample K)
include hG

/-- The centralizer in `N` of `coreIn K N` is not trivial. -/
theorem centralizer_coreIn_ne_bot (N : OpenNormalSubgroup G) :
    N.toSubgroup ⊓ Subgroup.centralizer (coreIn K N.toSubgroup : Set G) ≠ ⊥ := by
  classical
  intro hbot
  have hNn := N.isNormal'
  set L := coreIn K N.toSubgroup
  have hL : IsClosedNormalIn L N.toSubgroup := isClosedNormalIn_coreIn hG.isClosed N
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen'
  /- No finite intersection of conjugates of `L` is trivial. -/
  have key (t : Finset G) : ∃ E, IsClosedNormalIn E N.toSubgroup ∧ E ≠ ⊥ ∧
      ∀ g ∈ t, E ≤ MulAut.conj g • L := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨N.toSubgroup, ⟨Subgroup.isClosed_of_isOpen _ N.isOpen', le_rfl,
        fun u _ h hh ↦ hNn.conj_mem h hh u⟩, fun h ↦ ?_, by simp⟩
      have h1 : IsOpen ((⊥ : Subgroup G) : Set G) := h ▸ N.isOpen'
      refine index_ne_zero_of_isOpen (Subgroup.isOpen_mono (bot_le : _ ≤ K) h1) hG.index_eq_zero
    | insert g t _ ih =>
      obtain ⟨E, hE, hE0, hEt⟩ := ih
      refine ⟨E ⊓ MulAut.conj g • L, hE.inf (hL.conj_smul g), fun h ↦ hE0 ?_, ?_⟩
      · rw [inf_comm, hG.inf_eq_bot_iff (hL.conj_smul g) hE] at h
        refine eq_bot_iff.mpr fun x hx ↦ ?_
        have h1 : g⁻¹ * x * g ∈ (⊥ : Subgroup G) := by
          rw [← hbot]
          refine ⟨by simpa using hNn.conj_mem x (hE.le hx) g⁻¹,
            Subgroup.mem_centralizer_iff.mpr fun l hl ↦ ?_⟩
          have h2 : g * l * g⁻¹ ∈ MulAut.conj g • L := by
            rw [mem_conj_smul]; simpa [mul_assoc] using hl
          have h3 := (show Commute _ _ from Subgroup.mem_centralizer_iff.mp (h hx) _ h2).map
            (MulAut.conj g⁻¹).toMonoidHom
          simpa [mul_assoc] using h3.eq
        simpa [Subgroup.mem_bot, mul_assoc, inv_mul_eq_one, eq_comm] using h1
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact inf_le_right
        · exact inf_le_left.trans (hEt x hx)
  have : Fintype (G ⧸ N.toSubgroup) := Fintype.ofFinite _
  obtain ⟨E, hE, hE0, hEt⟩ := key (Finset.univ.image (Quotient.out : G ⧸ N.toSubgroup → G))
  have hEg (g : G) : ∀ x ∈ E, g⁻¹ * x * g ∈ L := by
    intro x hx
    set o := (QuotientGroup.mk g : G ⧸ N.toSubgroup).out
    have h1 := mem_conj_smul.mp (hEt o (by simp [o]) hx)
    have h2 : o⁻¹ * g ∈ N.toSubgroup := QuotientGroup.eq.mp (Quotient.out_eq _)
    have h3 := hL.conj_mem _ (N.toSubgroup.inv_mem h2) _ h1
    simpa [mul_assoc] using h3
  set M := (Subgroup.normalClosure (E : Set G)).topologicalClosure
  have hMK : M ≤ K := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr fun x hx ↦ ?_)
      hG.isClosed
    obtain ⟨a, ha, h⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨c, rfl⟩ := isConj_iff.mp h
    have h1 := (hEg c⁻¹ a ha).2 1 N.toSubgroup.one_mem
    simpa using h1
  have h1 := hG.index_sup_ne_zero M (Subgroup.is_normal_topologicalClosure _)
    (Subgroup.isClosed_topologicalClosure _) fun h ↦ hE0 (eq_bot_iff.mpr (h ▸
      (Subgroup.subset_normalClosure.trans (Subgroup.le_topologicalClosure _) : (E : Set G) ⊆ M)))
  rw [sup_eq_left.mpr hMK] at h1
  exact h1 hG.index_eq_zero

/-- The centralizers of `coreIn K N` grow with `N`. -/
theorem centralizer_coreIn_mono {N N' : OpenNormalSubgroup G} (h : N'.toSubgroup ≤ N.toSubgroup) :
    N'.toSubgroup ⊓ Subgroup.centralizer (coreIn K N'.toSubgroup : Set G) ≤
      N.toSubgroup ⊓ Subgroup.centralizer (coreIn K N.toSubgroup : Set G) := by
  refine fun c hc ↦ ⟨h hc.1, hG.mem_centralizer_of_inf
    (isClosedNormalIn_coreIn hG.isClosed N) N' (h hc.1) ?_⟩
  have hle : coreIn K N.toSubgroup ⊓ N'.toSubgroup ≤ coreIn K N'.toSubgroup :=
    fun x hx ↦ ⟨hx.2, fun y hy ↦ hx.1.2 y (h hy)⟩
  exact Subgroup.centralizer_le hle hc.2

end MinimalCounterexample

end RelativeBurnside
