module

public import Mathlib.GroupTheory.Schreier
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import TauCeti.Topology.Algebra.Group.Profinite.Basic
public import TauCeti.Topology.Algebra.Group.Generation

/-! # Directed families of normal subgroups -/

@[expose] public section

open Pointwise

namespace RelativeBurnside

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G]

/-- If countably many closed sets cover a closed subgroup `E`, one of them contains a coset of
an open subgroup of `E`. -/
theorem exists_coset_subset {E : Subgroup G} (hE : IsClosed (E : Set G)) {C : ℕ → Set G}
    (hC : ∀ n, IsClosed (C n)) (hcover : ∀ e ∈ E, ∃ n, e ∈ C n) :
    ∃ n, ∃ e ∈ E, ∃ Q : OpenNormalSubgroup G, ∀ q ∈ E, q ∈ Q → e * q ∈ C n := by
  have : CompactSpace E := isCompact_iff_compactSpace.mp hE.isCompact
  obtain ⟨n, e, he⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun n ↦ ((↑) : E → G) ⁻¹' C n) (fun n ↦ (hC n).preimage continuous_subtype_val)
    (by ext ⟨e, he⟩; simpa using hcover e he)
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.mp (isOpen_interior (s := ((↑) : E → G) ⁻¹' C n))
  have heV : (e : G) ∈ V := by
    have : e ∈ ((↑) : E → G) ⁻¹' V := by rw [hVe]; exact he
    exact this
  obtain ⟨Q, hQ⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hV.preimage (continuous_const_mul (e : G))) (by simpa using heV)
  refine ⟨n, e, e.2, Q, fun q hq hqQ ↦ ?_⟩
  have h : (e * ⟨q, hq⟩ : E) ∈ interior (((↑) : E → G) ⁻¹' C n) := by
    rw [← hVe]; exact hQ hqQ
  exact (interior_subset h : (e * ⟨q, hq⟩ : E) ∈ ((↑) : E → G) ⁻¹' C n)

/-- If countably many closed subgroups cover a closed subgroup `E`, one of them contains an open
subgroup of `E`. -/
theorem exists_inf_le {E : Subgroup G} (hE : IsClosed (E : Set G)) {C : ℕ → Subgroup G}
    (hC : ∀ n, IsClosed (C n : Set G)) (hcover : ∀ e ∈ E, ∃ n, e ∈ C n) :
    ∃ n, ∃ Q : OpenNormalSubgroup G, E ⊓ Q.toSubgroup ≤ C n := by
  obtain ⟨n, e, -, Q, h⟩ := exists_coset_subset hE hC hcover
  refine ⟨n, Q, fun q hq ↦ ?_⟩
  have h1 := h 1 E.one_mem Q.one_mem'
  rw [mul_one] at h1
  exact ((C n).mul_mem_cancel_left h1).mp (h q hq.1 hq.2)

/-- A proper closed subgroup lies in a proper open maximal subgroup. -/
theorem exists_isCoatom_isOpen {H : Subgroup G} (hH : IsClosed (H : Set G)) (hne : H ≠ ⊤) :
    ∃ R : Subgroup G, IsCoatom R ∧ IsOpen (R : Set G) ∧ H ≤ R := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ H := by
    by_contra! h; exact hne ((Subgroup.eq_top_iff' H).mpr h)
  obtain ⟨Q, hQ⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hH.isOpen_compl.preimage (continuous_mul_const x)) (by simpa using hx)
  let S := {n | ∃ R : Subgroup G, R ≠ ⊤ ∧ IsOpen (R : Set G) ∧ H ≤ R ∧ R.index = n}
  have hS : S.Nonempty := by
    refine ⟨_, H ⊔ Q.toSubgroup, fun h ↦ ?_, Subgroup.isOpen_mono le_sup_right Q.isOpen',
      le_sup_left, rfl⟩
    have hx' : x ∈ H ⊔ Q.toSubgroup := h ▸ Subgroup.mem_top x
    rw [sup_comm] at hx'
    obtain ⟨q, hq, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx'
    exact hQ (Q.inv_mem' hq) (by simpa using hy)
  obtain ⟨R, hR, hRo, hHR, hRi⟩ := Nat.sInf_mem hS
  refine ⟨R, ⟨hR, fun R' h ↦ ?_⟩, hRo, hHR⟩
  by_contra hne'
  have hRo' : IsOpen (R' : Set G) := Subgroup.isOpen_mono h.le hRo
  have : Finite (G ⧸ R) := R.quotient_finite_of_isOpen hRo
  have : R.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have h1 := Subgroup.index_strictAnti h
  rw [hRi] at h1
  exact (Nat.sInf_le (show R'.index ∈ S from ⟨R', hne', hRo', hHR.trans h.le, rfl⟩)).not_gt h1

/-- The combinatorial heart of `exists_index_ne_zero`: no such sequences exist if torsion
quotients of `G` are finite. -/
theorem false_of_seq (hZ : ∀ D : Subgroup G, D.Normal → IsClosed (D : Set G) →
      (∀ g, ∃ n > 0, g ^ n ∈ D) → D.index ≠ 0)
    {K : Subgroup G} (hK : ∀ g, ∃ n > 0, g ^ n ∈ K) {F R : ℕ → Subgroup G}
    (hF : ∀ k, (F k).Normal) (hR : ∀ k, IsCoatom (R k)) (hRo : ∀ k, IsOpen (R k : Set G))
    (hKR : ∀ k, K ≤ R k) (hFR : ∀ k, ¬ F k ≤ R k)
    (hFR' : ∀ k l, l ≠ k → F k ≤ (R l).normalCore) : False := by
  have hcore (k) : IsOpen ((R k).normalCore : Set G) := by
    have : Finite (G ⧸ R k) := (R k).quotient_finite_of_isOpen (hRo k)
    have : (R k).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
      ((R k).normalCore_isClosed (Subgroup.isClosed_of_isOpen _ (hRo k)))
  set D : Subgroup G := ⨅ k, (R k).normalCore with hD
  have hDn : D.Normal := Subgroup.normal_iInf_normal fun k ↦ inferInstance
  have hDc : IsClosed (D : Set G) := by
    rw [hD, Subgroup.coe_iInf]
    exact isClosed_iInter fun k ↦ Subgroup.isClosed_of_isOpen _ (hcore k)
  have hDle (k) : D ≤ (R k).normalCore := iInf_le _ k
  refine hZ D hDn hDc (fun g ↦ ?_) ?_
  · /- Every element has a power in `D`. -/
    set E : Subgroup G := (D ⊔ ⨆ k, F k).topologicalClosure with hE
    have hFE (k) : F k ≤ E :=
      (le_iSup F k).trans (le_sup_right.trans (Subgroup.le_topologicalClosure _))
    have hDE : D ≤ E := le_sup_left.trans (Subgroup.le_topologicalClosure _)
    have hEF (k) : E ≤ F k ⊔ (R k).normalCore := by
      refine Subgroup.topologicalClosure_minimal _ (sup_le ((hDle k).trans le_sup_right) ?_)
        (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right (hcore k)))
      refine iSup_le fun l ↦ ?_
      rcases eq_or_ne l k with rfl | h
      · exact le_sup_left
      · exact (hFR' l k h.symm).trans le_sup_right
    obtain ⟨n, e, he, Q, hQ⟩ := exists_coset_subset (E := E)
      (Subgroup.isClosed_topologicalClosure _)
      (C := fun n ↦ {x | ∀ k, (x * g) ^ (n + 1) ∈ R k})
      (fun n ↦ by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun k ↦ (Subgroup.isClosed_of_isOpen _ (hRo k)).preimage
          (by fun_prop : Continuous fun x : G ↦ (x * g) ^ (n + 1)))
      (fun x _ ↦ by
        obtain ⟨n, hn, h⟩ := hK (x * g)
        exact ⟨n - 1, fun k ↦ hKR k (by rwa [Nat.sub_add_cancel hn])⟩)
    /- All but finitely many `F k` lie in `Q ⊔ D`. -/
    obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, ∀ k ∉ t, F k ≤ D ⊔ Q.toSubgroup := by
      have ho : IsOpen ((D ⊔ Q.toSubgroup : Subgroup G) : Set G) :=
        Subgroup.isOpen_mono le_sup_right Q.isOpen'
      obtain ⟨t, ht'⟩ := ho.isClosed_compl.isCompact.elim_finite_subfamily_closed
        (fun k ↦ ((R k).normalCore : Set G))
        (fun k ↦ Subgroup.isClosed_of_isOpen _ (hcore k)) (by
          rw [← Subgroup.coe_iInf, ← hD]
          exact Set.disjoint_left.mpr fun x hx hxD ↦ hx (Subgroup.mem_sup_left hxD))
      refine ⟨t, fun k hk x hx ↦ ?_⟩
      by_contra hx'
      exact Set.disjoint_left.mp ht' hx'
        (Set.mem_iInter₂.mpr fun i hi ↦ hFR' k i (fun h ↦ hk (h ▸ hi)) hx)
    have key (k) (hk : k ∉ t) : g ^ (n + 1) ∈ (R k).normalCore := by
      have hv : ∀ v ∈ F k, (v * g) ^ (n + 1) ∈ R k := by
        intro v hv
        obtain ⟨f, hf, d, hd, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hEF k he)
        obtain ⟨d', hd', q, hq, hdq⟩ := Subgroup.mem_sup_of_normal_left.mp
          (ht k hk ((F k).mul_mem ((F k).inv_mem hf) hv))
        have hqE : q ∈ E := by
          rw [← eq_inv_mul_iff_mul_eq] at hdq
          rw [hdq]
          exact E.mul_mem (E.inv_mem (hDE hd')) (hFE k ((F k).mul_mem ((F k).inv_mem hf) hv))
        have h1 := hQ q hqE hq k
        have h2 : (QuotientGroup.mk' (R k).normalCore) ((f * d * q * g) ^ (n + 1)) =
            (QuotientGroup.mk' (R k).normalCore) ((v * g) ^ (n + 1)) := by
          have hd1 : QuotientGroup.mk' (R k).normalCore d = 1 :=
            (QuotientGroup.eq_one_iff d).mpr hd
          have hd2 : QuotientGroup.mk' (R k).normalCore d' = 1 :=
            (QuotientGroup.eq_one_iff d').mpr (hDle k hd')
          have h3 := congrArg (QuotientGroup.mk' (R k).normalCore) hdq
          simp only [map_mul, hd2, one_mul, map_inv] at h3
          simp only [map_pow, map_mul, hd1, mul_one, h3, mul_inv_cancel_left]
        have h4 := (R k).normalCore_le (QuotientGroup.eq.mp h2)
        exact ((R k).mul_mem_cancel_left ((R k).inv_mem h1)).mp h4
      intro x
      have hx : x ∈ R k ⊔ F k := by
        rw [(hR k).2 _ (lt_of_le_of_ne le_sup_left fun h ↦ hFR k (h ▸ le_sup_right))]
        exact Subgroup.mem_top x
      have := hF k
      obtain ⟨r, hr, u, hu, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
      have h1 := hv (u * (g * u⁻¹ * g⁻¹))
        ((F k).mul_mem hu ((hF k).conj_mem _ ((F k).inv_mem hu) g))
      have h2 : r * u * g ^ (n + 1) * (r * u)⁻¹ =
          r * (u * (g * u⁻¹ * g⁻¹) * g) ^ (n + 1) * r⁻¹ := by
        have : u * (g * u⁻¹ * g⁻¹) * g = u * g * u⁻¹ := by group
        rw [this, conj_pow]; group
      rw [h2]
      exact (R k).mul_mem ((R k).mul_mem hr h1) ((R k).inv_mem hr)
    refine ⟨(n + 1) * ∏ k ∈ t, (R k).normalCore.index, ?_, ?_⟩
    · refine Nat.mul_pos n.succ_pos (Finset.prod_pos fun k _ ↦ Nat.pos_of_ne_zero ?_)
      have : Finite (G ⧸ (R k).normalCore) := Subgroup.quotient_finite_of_isOpen _ (hcore k)
      exact Subgroup.index_ne_zero_of_finite
    · refine Subgroup.mem_iInf.mpr fun k ↦ ?_
      by_cases hk : k ∈ t
      · obtain ⟨c, hc⟩ := (Finset.dvd_prod_of_mem (fun k ↦ (R k).normalCore.index) hk).mul_left
          (n + 1)
        rw [hc, pow_mul]
        exact Subgroup.pow_mem _ (Subgroup.pow_index_mem _ g) _
      · rw [pow_mul]
        exact Subgroup.pow_mem _ (key k hk) _
  · /- `D` has infinite index. -/
    by_contra hi
    have : D.FiniteIndex := ⟨hi⟩
    have : Finite (G ⧸ D) := inferInstance
    have hinj : Function.Injective fun k ↦ (R k).normalCore.map (QuotientGroup.mk' D) := by
      intro k l h
      by_contra hkl
      have h' := congrArg (Subgroup.comap (QuotientGroup.mk' D)) h
      simp only [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr (hDle _)] at h'
      exact hFR k ((hFR' k l (Ne.symm hkl)).trans (h' ▸ (R k).normalCore_le))
    exact not_injective_infinite_finite _ hinj

/-- Let some power of every element lie in `K`, and let `T` be a directed family of closed normal
subgroups which together with `K` generates a dense subgroup. Then `K ⊔ T i` has finite index for
some `i`. -/
theorem exists_index_ne_zero (hZ : ∀ D : Subgroup G, D.Normal → IsClosed (D : Set G) →
      (∀ g, ∃ n > 0, g ^ n ∈ D) → D.index ≠ 0)
    {K : Subgroup G} (hKc : IsClosed (K : Set G)) (hK : ∀ g, ∃ n > 0, g ^ n ∈ K)
    {ι : Type*} [Nonempty ι] {T : ι → Subgroup G} (hT : ∀ i, (T i).Normal)
    (hTc : ∀ i, IsClosed (T i : Set G)) (hdir : Directed (· ≤ ·) T)
    (hdense : (K ⊔ ⨆ i, T i).topologicalClosure = ⊤) : ∃ i, (K ⊔ T i).index ≠ 0 := by
  by_contra! hinf
  have hclosed (i) : IsClosed ((K ⊔ T i : Subgroup G) : Set G) := by
    rw [Subgroup.mul_normal]
    exact (hKc.isCompact.mul (hTc i).isCompact).isClosed
  have step (j : ι) (P : OpenNormalSubgroup G) : ∃ i l : ι, ∃ R : Subgroup G,
      T j ≤ T i ∧ T i ≤ T l ∧ IsCoatom R ∧ IsOpen (R : Set G) ∧ K ≤ R ∧ T i ≤ R ∧
        ¬ T l ⊓ P.toSubgroup ≤ R := by
    /- Take `i` above `j` with `T i ⊔ P` as large as possible. -/
    let S := {n | ∃ i, T j ≤ T i ∧ (T i ⊔ P.toSubgroup).index = n}
    obtain ⟨i, hji, hi⟩ := Nat.sInf_mem (s := S) ⟨_, j, le_rfl, rfl⟩
    have hmax (l) (hl : T i ≤ T l) : T l ≤ T i ⊔ P.toSubgroup := by
      by_contra hcon
      have hlt : T i ⊔ P.toSubgroup < T l ⊔ P.toSubgroup :=
        lt_of_le_of_ne (sup_le_sup_right hl _) fun h ↦ hcon (h ▸ le_sup_left)
      have : Finite (G ⧸ (T i ⊔ P.toSubgroup)) :=
        Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_mono le_sup_right P.isOpen')
      have : (T i ⊔ P.toSubgroup).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have h1 := Subgroup.index_strictAnti hlt
      rw [hi] at h1
      exact (Nat.sInf_le (show _ ∈ S from ⟨l, hji.trans hl, rfl⟩)).not_gt h1
    obtain ⟨R, hR, hRo, hle⟩ := exists_isCoatom_isOpen (hclosed i) fun h ↦ by
      have := hinf i
      rw [h, Subgroup.index_top] at this
      exact one_ne_zero this
    have hKR : K ≤ R := le_sup_left.trans hle
    have hTR : T i ≤ R := le_sup_right.trans hle
    by_contra! hcon
    have hall (l) (hl : T i ≤ T l) : T l ≤ R := by
      intro x hx
      have := hT i
      obtain ⟨y, hy, p, hp, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (hmax l hl hx)
      exact R.mul_mem (hTR hy) (hcon i l R hji hl hR hRo hKR hTR
        ⟨((T l).mul_mem_cancel_left (hl hy)).mp hx, hp⟩)
    refine hR.1 (top_le_iff.mp (hdense ▸ Subgroup.topologicalClosure_minimal _
      (sup_le hKR (iSup_le fun a ↦ ?_)) (Subgroup.isClosed_of_isOpen _ hRo)))
    obtain ⟨l, hl, hal⟩ := hdir i a
    exact hal.trans (hall l hl)
  choose i l R h1 h2 h3 h4 h5 h6 h7 using step
  have hcore (j P) : IsOpen ((R j P).normalCore : Set G) := by
    have : Finite (G ⧸ R j P) := (R j P).quotient_finite_of_isOpen (h4 j P)
    have : (R j P).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
      ((R j P).normalCore_isClosed (Subgroup.isClosed_of_isOpen _ (h4 j P)))
  let next (s : ι × OpenNormalSubgroup G) : ι × OpenNormalSubgroup G :=
    (l s.1 s.2, { toSubgroup := s.2.toSubgroup ⊓ (R s.1 s.2).normalCore
                  isOpen' := s.2.isOpen'.inter (hcore _ _) })
  let s (k : ℕ) : ι × OpenNormalSubgroup G :=
    next^[k] (Classical.arbitrary ι, { toSubgroup := ⊤, isOpen' := isOpen_univ })
  have hs (k) : s (k + 1) = next (s k) := Function.iterate_succ_apply' next k _
  have hT1 (k) : T (s k).1 ≤ T (s (k + 1)).1 := by
    rw [hs]; exact (h1 _ _).trans (h2 _ _)
  have hP1 (k) : (s (k + 1)).2.toSubgroup = (s k).2.toSubgroup ⊓
      (R (s k).1 (s k).2).normalCore := by rw [hs]
  have hTm : Monotone fun k ↦ T (s k).1 := monotone_nat_of_le_succ hT1
  have hPm : Antitone fun k ↦ (s k).2.toSubgroup :=
    antitone_nat_of_succ_le fun k ↦ (hP1 k).le.trans inf_le_left
  refine false_of_seq hZ hK (F := fun k ↦ T (s (k + 1)).1 ⊓ (s k).2.toSubgroup)
    (R := fun k ↦ R (s k).1 (s k).2) (fun k ↦ ?_) (fun k ↦ h3 _ _) (fun k ↦ h4 _ _)
    (fun k ↦ h5 _ _) (fun k ↦ ?_) fun k m hkm ↦ ?_
  · have := hT (s (k + 1)).1
    exact Subgroup.normal_inf_normal _ _
  · rw [hs]; exact h7 _ _
  · rcases lt_or_gt_of_ne hkm with h | h
    · exact inf_le_right.trans ((hPm (Nat.succ_le_of_lt h)).trans ((hP1 m).le.trans inf_le_right))
    · have := hT (s (k + 1)).1
      exact inf_le_left.trans (Subgroup.normal_le_normalCore.mpr
        ((hTm (Nat.succ_le_of_lt h)).trans ((h1 _ _).trans (h6 _ _))))

end RelativeBurnside
