module

public import RelativeBurnside.Kernel

/-! # A closed subgroup containing a power of every element has finite index -/

@[expose] public section

open Pointwise

namespace RelativeBurnside

variable {G : Type*} [Group G]

theorem conj_smul_eq_self {r : G} {D : Subgroup G} (h : ∀ x ∈ D, Commute x r) :
    MulAut.conj r • D = D := by
  ext x
  rw [mem_conj_smul]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h1 := h _ hx
    have h2 : r⁻¹ * x * r = x := by
      have := h1.eq
      calc r⁻¹ * x * r = r * (r⁻¹ * x * r) * r⁻¹ := by rw [← this]; group
        _ = x := by group
    rwa [h2] at hx
  · rwa [mul_assoc, (h x hx).eq, inv_mul_cancel_left]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G]

theorem MinimalCounterexample.false {K : Subgroup G} (hG : MinimalCounterexample K) : False := by
  obtain ⟨g, P, n, hn, hP⟩ := hG.exists_forall_pow_mem_coreIn
  have hPn := P.isNormal'
  set W := P.toSubgroup ⊓ Subgroup.centralizer (coreIn K P.toSubgroup : Set G)
  have hW : IsClosedNormalIn W P.toSubgroup :=
    (MinimalCounterexample.isClosedNormalIn_coreIn hG.isClosed P).centralizer
  /- `(p, B)` is `m`-free if `B` meets its first `m - 1` translates by `g * p` trivially. -/
  let Free (m : ℕ) (p : G) (B : Subgroup G) : Prop :=
    ∀ i, 1 ≤ i → i < m → B ⊓ MulAut.conj ((g * p) ^ i) • B = ⊥
  let Test (B : Subgroup G) : Prop :=
    (∃ N : OpenNormalSubgroup G, IsClosedNormalIn B N.toSubgroup) ∧ B ≠ ⊥ ∧ B ≤ W
  obtain ⟨m, hm, ⟨p, hp, B₀, ⟨⟨N₀, hN₀⟩, hB₀, hB₀W⟩, hfree₀⟩, hmax⟩ : ∃ m, 1 ≤ m ∧
      (∃ p ∈ P.toSubgroup, ∃ B, Test B ∧ Free m p B) ∧
      ¬ ∃ p ∈ P.toSubgroup, ∃ B, Test B ∧ Free (m + 1) p B := by
    by_contra! hcon
    have hall : ∀ m, 1 ≤ m → ∃ p ∈ P.toSubgroup, ∃ B, Test B ∧ Free m p B := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact ⟨1, P.one_mem', W, ⟨⟨P, hW⟩, hG.centralizer_coreIn_ne_bot P, le_rfl⟩,
          fun i h1 h2 ↦ absurd h2 (by lia)⟩
      | succ m hm ih => exact hcon m hm ih
    obtain ⟨p, hp, B, ⟨-, hB, hBW⟩, hfree⟩ := hall (n + 1) (by lia)
    refine hB ?_
    have h1 := hfree n hn n.lt_succ_self
    rwa [conj_smul_eq_self fun x hx ↦
      (Subgroup.mem_centralizer_iff.mp (hBW hx).2 _ (hP p hp)).symm, inf_idem] at h1
  /- Shrink the test group so that it lies in `P`, normally. -/
  set B := B₀ ⊓ P.toSubgroup
  set N := N₀ ⊓ P
  have hNP : N.toSubgroup ≤ P.toSubgroup := inf_le_right
  have hBN : IsClosedNormalIn B N.toSubgroup := hN₀.inf_inf P
  have hB : B ≠ ⊥ := hG.inf_ne_bot hN₀ hB₀ P
  have hBW : B ≤ W := inf_le_left.trans hB₀W
  have hfree : Free m p B := fun i h1 h2 ↦ eq_bot_iff.mpr <| by
    rw [← hfree₀ i h1 h2, Subgroup.smul_inf]
    exact inf_le_inf inf_le_left inf_le_left
  have step1 : ∀ r ∈ B, ∀ C ≤ B, Test C →
      C ⊓ MulAut.conj r • MulAut.conj ((g * p) ^ m) • C ≠ ⊥ := by
    intro r hr C hCB hC
    have horbit : ∀ i < m, MulAut.conj ((r * (g * p)) ^ i) • C =
        MulAut.conj ((g * p) ^ i) • C := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', map_mul, map_mul, mul_smul, mul_smul, ih (by lia),
          ← mul_smul (MulAut.conj (g * p)), ← map_mul, ← pow_succ']
        refine conj_smul_eq_self fun x hx ↦ ?_
        have h1 := (hG.inf_eq_bot_iff hBN (hBN.conj_smul _)).mp (hfree (i + 1) (by lia) hi)
        exact (Subgroup.mem_centralizer_iff.mp
          (h1 (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hCB hx)) r hr).symm
    intro hbot
    refine hmax ⟨g⁻¹ * r * g * p, P.toSubgroup.mul_mem
      (by simpa using hPn.conj_mem r (hNP (hBN.le hr)) g⁻¹) hp, C, hC, fun i h1 h2 ↦ ?_⟩
    have h3 : g * (g⁻¹ * r * g * p) = r * (g * p) := by group
    rw [h3]
    rcases (Nat.lt_succ_iff.mp h2).lt_or_eq with h | rfl
    · rw [horbit i h, eq_bot_iff, ← hfree i h1 h]
      exact inf_le_inf hCB (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hCB)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [pow_succ', map_mul, map_mul, mul_smul, mul_smul, horbit j (by lia),
        ← mul_smul (MulAut.conj (g * p)), ← map_mul, ← pow_succ']
      exact hbot
  have step2 : ∀ r ∈ B, ∀ C ≤ B, Test C → C ⊓ MulAut.conj r • C ≠ ⊥ := by
    intro r hr C hCB hC
    obtain ⟨⟨N', hCN⟩, -, hCW⟩ := id hC
    set a := (g * p) ^ m
    have hE : MulAut.conj a • (C ⊓ MulAut.conj a⁻¹ • C) = C ⊓ MulAut.conj a • C := by
      rw [Subgroup.smul_inf, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul, inf_comm]
    have h1 := step1 r hr (C ⊓ MulAut.conj a⁻¹ • C) (inf_le_left.trans hCB)
      ⟨⟨N', hCN.inf (hCN.conj_smul _)⟩, fun h ↦ by
        have h2 := step1 1 B.one_mem C hCB hC
        rw [map_one, one_smul] at h2
        rw [h, Subgroup.smul_bot] at hE
        exact h2 hE.symm, inf_le_left.trans hCW⟩
    intro h2
    refine h1 (eq_bot_iff.mpr ?_)
    rw [hE, ← h2]
    exact inf_le_inf inf_le_left
      (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr inf_le_left)
  have step3 : ∀ r ∈ B, ∀ (M : OpenNormalSubgroup G) (H : Subgroup G),
      IsClosedNormalIn H M.toSubgroup → ∀ c ∈ M.toSubgroup,
      c ∈ Subgroup.centralizer (H : Set G) →
      c ∈ Subgroup.centralizer ((MulAut.conj r • H : Subgroup G) : Set G) := by
    intro r hr M H hH c hcM hc
    have hY := hH.centralizer
    have hHY : H ⊓ (M.toSubgroup ⊓ Subgroup.centralizer (H : Set G)) = ⊥ :=
      (hG.inf_eq_bot_iff hH hY).mpr inf_le_right
    set Y := M.toSubgroup ⊓ Subgroup.centralizer (H : Set G)
    have hHr := hH.conj_smul r
    have hD := hHr.inf hY
    refine (hG.inf_eq_bot_iff hHr hY).mp ?_ ⟨hcM, hc⟩
    set D := MulAut.conj r • H ⊓ Y
    have hDB : D ⊓ B = ⊥ := by
      by_contra hne
      have hE : IsClosedNormalIn (D ⊓ B) (M ⊓ N).toSubgroup :=
        ⟨hD.isClosed.inter hBN.isClosed, inf_le_inf hD.le hBN.le, fun u hu x hx ↦
          ⟨hD.conj_mem u hu.1 x hx.1, hBN.conj_mem u hu.2 x hx.2⟩⟩
      refine step2 r⁻¹ (B.inv_mem hr) (D ⊓ B) inf_le_right
        ⟨⟨_, hE⟩, hne, inf_le_right.trans hBW⟩ (eq_bot_iff.mpr ?_)
      rw [← hHY]
      intro x hx
      refine ⟨?_, hx.1.1.2⟩
      have h1 := mem_conj_smul.mp (mem_conj_smul.mp hx.2).1.1
      simpa [mul_assoc] using h1
    by_contra hne
    refine hG.inf_ne_bot hD hne N (eq_bot_iff.mpr fun x hx ↦ ?_)
    have h1 : IsClosedNormalIn (D ⊓ N.toSubgroup) (M ⊓ N).toSubgroup := hD.inf_inf N
    have h2 : IsClosedNormalIn (B ⊓ M.toSubgroup) (M ⊓ N).toSubgroup :=
      ⟨(hBN.inf_inf M).isClosed, fun x hx ↦ ⟨hx.2, hBN.le hx.1⟩, fun u hu ↦
        (hBN.inf_inf M).conj_mem u ⟨hu.2, hu.1⟩⟩
    have h3 : x ∈ Subgroup.centralizer (B : Set G) := by
      refine hG.mem_centralizer_of_inf hBN M hx.2 ((hG.inf_eq_bot_iff h2 h1).mp ?_ hx)
      exact eq_bot_iff.mpr (hDB ▸ fun y hy ↦ ⟨hy.2.1, hy.1.1⟩)
    have h4 : r⁻¹ * x * r ∈ H := mem_conj_smul.mp hx.1.1
    rw [mul_assoc, ← Subgroup.mem_centralizer_iff.mp h3 r hr, inv_mul_cancel_left] at h4
    exact hHY ▸ ⟨h4, hx.1.2⟩
  refine hB (eq_bot_iff.mpr (hG.centralizerKernel_eq_bot ▸ fun r hr M H hH c hcM hc ↦
    ⟨step3 r hr M H hH c hcM hc, step3 r⁻¹ (B.inv_mem hr) M H hH c hcM hc⟩))

/-- The main theorem, for groups whose torsion sections are finite. -/
theorem TorsionFinite.index_ne_zero_of_forall_pow_mem (hZ : TorsionFinite G) {K : Subgroup G}
    (hKc : IsClosed (K : Set G)) (hK : ∀ g, ∃ n > 0, g ^ n ∈ K) : K.index ≠ 0 := by
  intro hK0
  /- Divide by a maximal closed normal subgroup `M` such that `K ⊔ M` has infinite index. -/
  obtain ⟨M, -, ⟨hMn, hMc, hM0⟩, hmax⟩ := zorn_le_nonempty₀
    {M : Subgroup G | M.Normal ∧ IsClosed (M : Set G) ∧ (K ⊔ M).index = 0} (by
      intro c hc hchain y hy
      have hcn (T : c) : (T : Subgroup G).Normal := (hc T.2).1
      have hSn : (⨆ T : c, (T : Subgroup G)).Normal := inferInstance
      set M := (⨆ T : c, (T : Subgroup G)).topologicalClosure
      have hle (T) (hT : T ∈ c) : T ≤ M :=
        (le_iSup (fun T : c ↦ (T : Subgroup G)) ⟨T, hT⟩).trans (Subgroup.le_topologicalClosure _)
      have hMn : M.Normal := Subgroup.is_normal_topologicalClosure _
      have hMc : IsClosed (M : Set G) := Subgroup.isClosed_topologicalClosure _
      refine ⟨M, ⟨hMn, hMc, ?_⟩, hle⟩
      by_contra hi
      have hS : IsOpen ((K ⊔ M : Subgroup G) : Set G) := isOpen_of_index_ne_zero
        (isClosed_sup hKc hMc fun k _ t ht ↦ hMn.conj_mem t ht k) hi
      have : Nonempty c := ⟨⟨y, hy⟩⟩
      obtain ⟨T, hT⟩ := exists_relIndex_ne_zero hZ hS hKc le_sup_left hK
        (T := fun T : c ↦ (T : Subgroup G))
        (fun T ↦ ⟨(hc T.2).2.1, (hle T T.2).trans le_sup_right,
          fun u _ t ht ↦ (hcn T).conj_mem t ht u⟩)
        (hchain.directedOn.directed_val)
        (sup_le (le_sup_left.trans (Subgroup.le_topologicalClosure _))
          (Subgroup.topologicalClosure_mono le_sup_right))
      refine mul_ne_zero hT hi ?_
      rw [Subgroup.relIndex_mul_index (sup_le_sup_left (hle T T.2) K)]
      exact (hc T.2).2.2)
    ⊥ ⟨inferInstance, isClosed_singleton, by rwa [sup_bot_eq]⟩
  set f := QuotientGroup.mk' M
  have hf : Continuous f := QuotientGroup.continuous_mk
  have hfs : Function.Surjective f := QuotientGroup.mk'_surjective _
  refine MinimalCounterexample.false (K := K.map f) ⟨hZ.quotient M,
    (hKc.isCompact.image hf).isClosed, fun x ↦ ?_, ?_, fun M' hM'n hM'c hM' ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := hfs x
    obtain ⟨n, hn, h⟩ := hK g
    exact ⟨n, hn, _, h, map_pow f g n⟩
  · rw [← Subgroup.index_comap_of_surjective _ hfs, Subgroup.comap_map_eq,
      QuotientGroup.ker_mk', hM0]
  · intro h0
    have hMle : M ≤ M'.comap f := fun x hx ↦ by
      have h1 : f x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [Subgroup.mem_comap, h1]
      exact M'.one_mem
    have h1 := hmax ⟨hM'n.comap f, hM'c.preimage hf, by
      rw [← Subgroup.index_comap_of_surjective _ hfs] at h0
      refine Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le (sup_le ?_ ?_))
      · exact (Subgroup.le_comap_map f K).trans (Subgroup.comap_mono le_sup_left)
      · exact Subgroup.comap_mono le_sup_right⟩ hMle
    refine hM' (eq_bot_iff.mpr fun x hx ↦ ?_)
    obtain ⟨g, rfl⟩ := hfs x
    exact (QuotientGroup.eq_one_iff g).mpr (h1 hx)

end RelativeBurnside
