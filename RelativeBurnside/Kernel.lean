module

public import RelativeBurnside.Centralizer

/-! # The kernel of the action on centralizers is trivial -/

@[expose] public section

open Pointwise

namespace RelativeBurnside

variable {G : Type*} [Group G]

theorem mem_centralizer_conj_smul {x c : G} {H : Subgroup G} :
    c ∈ Subgroup.centralizer ((MulAut.conj x • H : Subgroup G) : Set G) ↔
      x⁻¹ * c * x ∈ Subgroup.centralizer (H : Set G) := by
  simp only [Subgroup.mem_centralizer_iff, SetLike.mem_coe]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have h1 := (show Commute _ _ from h (x * y * x⁻¹)
      (mem_conj_smul.mpr (by simpa [mul_assoc] using hy))).map (MulAut.conj x⁻¹).toMonoidHom
    simpa [mul_assoc] using h1.eq
  · have h1 := (show Commute _ _ from h _ (mem_conj_smul.mp hy)).map (MulAut.conj x).toMonoidHom
    simpa [mul_assoc] using h1.eq

theorem conj_pow_mem_coreIn {K N : Subgroup G} [hN : N.Normal] {a e : G}
    (h : ∀ q ∈ N, e * q * a * (e * q)⁻¹ ∈ K) : e * a ^ N.index * e⁻¹ ∈ coreIn K N := by
  refine ⟨hN.conj_mem _ (Subgroup.pow_index_mem N a) e, fun x hx ↦ ?_⟩
  have h1 := K.pow_mem (h (e⁻¹ * x * e) (by simpa using hN.conj_mem x hx e⁻¹)) N.index
  rw [conj_pow] at h1
  simpa [mul_assoc] using h1

theorem conj_mem_coreIn {K N : Subgroup G} [hN : N.Normal] {k l : G} (hk : k ∈ K)
    (hl : l ∈ coreIn K N) : k * l * k⁻¹ ∈ coreIn K N := by
  refine ⟨hN.conj_mem l hl.1 k, fun x hx ↦ ?_⟩
  have h1 := K.mul_mem (K.mul_mem hk (hl.2 (k⁻¹ * x * k)
    (by simpa using hN.conj_mem x hx k⁻¹))) (K.inv_mem hk)
  simpa [mul_assoc] using h1

variable [TopologicalSpace G]

/-- The elements `g` such that `H` and its conjugates by `g` and `g⁻¹` have the same centralizer
in `N`, whenever `H` is closed and normal in the open normal subgroup `N`. -/
def centralizerKernel (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Subgroup G where
  carrier := {g | ∀ (N : OpenNormalSubgroup G) (H : Subgroup G), IsClosedNormalIn H N.toSubgroup →
    ∀ c ∈ N.toSubgroup, c ∈ Subgroup.centralizer (H : Set G) →
      c ∈ Subgroup.centralizer ((MulAut.conj g • H : Subgroup G) : Set G) ∧
      c ∈ Subgroup.centralizer ((MulAut.conj g⁻¹ • H : Subgroup G) : Set G)}
  one_mem' := fun N H _ c _ hc ↦ by simpa using hc
  mul_mem' := fun {a b} ha hb N H hH c hcN hc ↦ by
    rw [mul_inv_rev, map_mul, map_mul, mul_smul, mul_smul]
    exact ⟨(ha N _ (hH.conj_smul b) c hcN (hb N H hH c hcN hc).1).1,
      (hb N _ (hH.conj_smul a⁻¹) c hcN (ha N H hH c hcN hc).2).2⟩
  inv_mem' := fun {a} ha N H hH c hcN hc ↦ by
    rw [inv_inv]; exact (ha N H hH c hcN hc).symm

variable [IsTopologicalGroup G]

theorem centralizerKernel_normal : (centralizerKernel G).Normal := by
  refine ⟨fun g hg x N H hH c hcN hc ↦ ?_⟩
  have h1 := hg N _ (hH.conj_smul x⁻¹) (x⁻¹ * c * x)
    (by simpa using N.isNormal'.conj_mem c hcN x⁻¹)
    (mem_centralizer_conj_smul.mpr (by simpa [mul_assoc] using hc))
  simp only [mem_centralizer_conj_smul] at h1 ⊢
  simpa [mul_assoc] using h1

theorem isClosed_centralizerKernel [T2Space G] : IsClosed (centralizerKernel G : Set G) := by
  have : (centralizerKernel G : Set G) = ⋂ (N : OpenNormalSubgroup G) (H : Subgroup G)
      (_ : IsClosedNormalIn H N.toSubgroup) (c ∈ N.toSubgroup)
      (_ : c ∈ Subgroup.centralizer (H : Set G)), {g | ∀ h ∈ H,
        h * (g⁻¹ * c * g) = g⁻¹ * c * g * h ∧ h * (g * c * g⁻¹) = g * c * g⁻¹ * h} := by
    ext g
    simp only [Set.mem_iInter]
    refine forall_congr' fun N ↦ forall_congr' fun H ↦ forall_congr' fun hH ↦
      forall_congr' fun c ↦ forall_congr' fun hcN ↦ forall_congr' fun hc ↦ ?_
    rw [mem_centralizer_conj_smul, mem_centralizer_conj_smul, inv_inv]
    simp only [Subgroup.mem_centralizer_iff, SetLike.mem_coe, Set.mem_ofPred_eq, forall_and]
  rw [this]
  refine isClosed_iInter fun N ↦ isClosed_iInter fun H ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun c ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
  simp only [Set.ofPred_forall]
  exact isClosed_biInter fun h _ ↦
    (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

namespace MinimalCounterexample

variable {K : Subgroup G} (hG : MinimalCounterexample K)
include hG

/-- In an open subgroup `S`, some conjugate of a power of `g` lies in some `coreIn K N`. -/
theorem exists_conj_pow_mem_coreIn {S : Subgroup G} (hS : IsOpen (S : Set G)) (g : G) :
    ∃ v ∈ S, ∃ N : OpenNormalSubgroup G, ∃ n > 0, v * g ^ n * v⁻¹ ∈ coreIn K N.toSubgroup := by
  obtain ⟨n, e, he, Q, hQ⟩ := exists_coset_subset (Subgroup.isClosed_of_isOpen _ hS)
    (C := fun n ↦ {y | y * g ^ (n + 1) * y⁻¹ ∈ K})
    (fun n ↦ hG.isClosed.preimage (by fun_prop : Continuous fun y : G ↦ y * g ^ (n + 1) * y⁻¹))
    (fun y _ ↦ by
      obtain ⟨n, hn, h⟩ := hG.exists_pow_mem (y * g * y⁻¹)
      refine ⟨n - 1, ?_⟩
      rw [conj_pow] at h
      rwa [Set.mem_ofPred_eq, Nat.sub_add_cancel hn])
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hS.inter Q.isOpen') ⟨S.one_mem, Q.one_mem'⟩
  have hNn := N.isNormal'
  refine ⟨e, he, N, (n + 1) * N.toSubgroup.index, Nat.mul_pos n.succ_pos
    (Nat.pos_of_ne_zero (index_ne_zero_of_isOpen N.isOpen')), ?_⟩
  rw [pow_mul]
  exact conj_pow_mem_coreIn fun q hq ↦ hQ q (hN hq).1 (hN hq).2

/-- One power sends a whole coset of some `N` into `coreIn K N`. -/
theorem exists_forall_pow_mem_coreIn : ∃ g : G, ∃ N : OpenNormalSubgroup G, ∃ n > 0,
    ∀ p ∈ N.toSubgroup, (g * p) ^ n ∈ coreIn K N.toSubgroup := by
  obtain ⟨n, ⟨g, v⟩, -, Q, hQ⟩ := exists_coset_subset (G := G × G) (E := ⊤) isClosed_univ
    (C := fun n ↦ {y | y.2 * y.1 ^ (n + 1) * y.2⁻¹ ∈ K})
    (fun n ↦ hG.isClosed.preimage
      (by fun_prop : Continuous fun y : G × G ↦ y.2 * y.1 ^ (n + 1) * y.2⁻¹))
    (fun y _ ↦ by
      obtain ⟨n, hn, h⟩ := hG.exists_pow_mem (y.2 * y.1 * y.2⁻¹)
      refine ⟨n - 1, ?_⟩
      rw [conj_pow] at h
      rwa [Set.mem_ofPred_eq, Nat.sub_add_cancel hn])
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((Q.isOpen'.preimage (by fun_prop : Continuous fun x : G ↦ (x, (1 : G)))).inter
      (Q.isOpen'.preimage (by fun_prop : Continuous fun x : G ↦ ((1 : G), x))))
    ⟨Q.one_mem', Q.one_mem'⟩
  have hNn := N.isNormal'
  refine ⟨v * g * v⁻¹, N, (n + 1) * N.toSubgroup.index, Nat.mul_pos n.succ_pos
    (Nat.pos_of_ne_zero (index_ne_zero_of_isOpen N.isOpen')), fun p hp ↦ ?_⟩
  have hp' : v⁻¹ * p * v ∈ N.toSubgroup := by simpa using hNn.conj_mem p hp v⁻¹
  have h1 : v * g * v⁻¹ * p = v * (g * (v⁻¹ * p * v)) * v⁻¹ := by group
  rw [h1, conj_pow, pow_mul]
  refine conj_pow_mem_coreIn fun q hq ↦ ?_
  have h2 := hQ ((v⁻¹ * p * v, 1) * (1, q)) (Subgroup.mem_top _)
    (Q.mul_mem' (hN hp').1 (hN hq).2)
  simpa using h2

theorem centralizerKernel_eq_bot : centralizerKernel G = ⊥ := by
  by_contra hne
  set Z := centralizerKernel G
  have hZn : Z.Normal := centralizerKernel_normal
  set S := K ⊔ Z
  have hSo : IsOpen (S : Set G) := isOpen_of_index_ne_zero
    (isClosed_sup hG.isClosed isClosed_centralizerKernel fun k _ z hz ↦ hZn.conj_mem z hz k)
    (hG.index_sup_ne_zero Z hZn isClosed_centralizerKernel hne)
  have hKS : K ≤ S := le_sup_left
  let Q (N : OpenNormalSubgroup G) : Subgroup G :=
    N.toSubgroup ⊓ Subgroup.centralizer (coreIn K N.toSubgroup : Set G)
  have hL (N : OpenNormalSubgroup G) := isClosedNormalIn_coreIn hG.isClosed N
  have hQ (N) : IsClosedNormalIn (Q N) N.toSubgroup := (hL N).centralizer
  have hQmono {N N' : OpenNormalSubgroup G} (h : N'.toSubgroup ≤ N.toSubgroup) : Q N' ≤ Q N :=
    hG.centralizer_coreIn_mono h
  /- `S` normalizes every `Q N`. -/
  have hSQ (N) : ∀ s ∈ S, ∀ c ∈ Q N, s * c * s⁻¹ ∈ Q N := by
    intro s hs c hc
    have hNn := N.isNormal'
    refine ⟨hNn.conj_mem c hc.1 s, ?_⟩
    obtain ⟨k, hk, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hs
    have h1 : z * c * z⁻¹ ∈ Subgroup.centralizer (coreIn K N.toSubgroup : Set G) := by
      have := (hz N _ (hL N) c hc.1 hc.2).2
      rwa [mem_centralizer_conj_smul, inv_inv] at this
    refine Subgroup.mem_centralizer_iff.mpr fun l hl ↦ ?_
    have h2 := (show Commute _ _ from Subgroup.mem_centralizer_iff.mp h1 _
      (conj_mem_coreIn (K.inv_mem hk) hl)).map (MulAut.conj k).toMonoidHom
    simpa [mul_assoc] using h2.eq
  let T (N : OpenNormalSubgroup G) : Subgroup G := S ⊓ Subgroup.centralizer (Q N : Set G)
  have hT (N) : IsClosedNormalIn (T N) S := by
    refine ⟨(Subgroup.isClosed_of_isOpen _ hSo).inter (Set.isClosed_centralizer _), inf_le_left,
      fun s hs t ht ↦ ⟨S.mul_mem (S.mul_mem hs ht.1) (S.inv_mem hs),
        Subgroup.mem_centralizer_iff.mpr fun c hc ↦ ?_⟩⟩
    have h2 := (show Commute _ _ from Subgroup.mem_centralizer_iff.mp ht.2 _
      (hSQ N s⁻¹ (S.inv_mem hs) c hc)).map (MulAut.conj s).toMonoidHom
    simpa [mul_assoc] using h2.eq
  have hTanti {N N' : OpenNormalSubgroup G} (h : N'.toSubgroup ≤ N.toSubgroup) : T N ≤ T N' :=
    inf_le_inf_left _ (Subgroup.centralizer_le (hQmono h))
  have hTdir : Directed (· ≤ ·) T := fun N N' ↦ ⟨N ⊓ N', hTanti inf_le_left, hTanti inf_le_right⟩
  set U := (⨆ N, T N).topologicalClosure
  have hTU (N) : T N ≤ U := (le_iSup T N).trans (Subgroup.le_topologicalClosure _)
  have hU : IsClosedNormalIn U S := by
    refine ⟨Subgroup.isClosed_topologicalClosure _, Subgroup.topologicalClosure_minimal _
      (iSup_le fun N ↦ (hT N).le) (Subgroup.isClosed_of_isOpen _ hSo), fun s hs x hx ↦ ?_⟩
    have h1 : U ≤ U.comap (MulAut.conj s).toMonoidHom := by
      refine Subgroup.topologicalClosure_minimal _ (iSup_le fun N t ht ↦ ?_)
        ((Subgroup.isClosed_topologicalClosure _).preimage
          (by fun_prop : Continuous fun x : G ↦ s * x * s⁻¹))
      exact hTU N ((hT N).conj_mem s hs t ht)
    exact h1 hx
  have hUi : U.relIndex S ≠ 0 := by
    refine hG.torsionFinite S U hSo hU fun g hg ↦ ?_
    obtain ⟨v, hv, N, n, hn, h⟩ := hG.exists_conj_pow_mem_coreIn hSo g
    refine ⟨n, hn, hTU N ⟨S.pow_mem hg n, Subgroup.mem_centralizer_iff.mpr fun c hc ↦ ?_⟩⟩
    have h2 := (show Commute _ _ from Subgroup.mem_centralizer_iff.mp
      (hSQ N v hv c hc).2 _ h).symm.map (MulAut.conj v⁻¹).toMonoidHom
    simpa [mul_assoc] using h2.eq
  have hKU : IsOpen ((K ⊔ U : Subgroup G) : Set G) := by
    refine isOpen_of_index_ne_zero (isClosed_sup hG.isClosed hU.isClosed
      fun k hk ↦ hU.conj_mem k (hKS hk)) fun h ↦ ?_
    have h1 : U.index ≠ 0 := by
      rw [← Subgroup.relIndex_mul_index hU.le]
      exact mul_ne_zero hUi (index_ne_zero_of_isOpen hSo)
    exact h1 (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_dvd_of_le le_sup_right))
  have hKUS : K ⊔ U ≤ S := sup_le hKS hU.le
  have : Nonempty (OpenNormalSubgroup G) :=
    ⟨{ toSubgroup := ⊤, isOpen' := isOpen_univ }⟩
  obtain ⟨N, hN⟩ := exists_relIndex_ne_zero hG.torsionFinite hKU hG.isClosed le_sup_left
    hG.exists_pow_mem (T := T)
    (fun N ↦ ⟨(hT N).isClosed, (hTU N).trans le_sup_right, fun u hu ↦ (hT N).conj_mem u (hKUS hu)⟩)
    hTdir (sup_le (le_sup_left.trans (Subgroup.le_topologicalClosure _))
      (Subgroup.topologicalClosure_mono le_sup_right))
  have hKT : ∀ k ∈ K, ∀ t ∈ T N, k * t * k⁻¹ ∈ T N := fun k hk ↦ (hT N).conj_mem k (hKS hk)
  set S₁ := K ⊔ T N
  have hS₁S : S₁ ≤ S := sup_le hKS (hT N).le
  have hS₁ : IsOpen (S₁ : Set G) := by
    refine isOpen_of_index_ne_zero (isClosed_sup hG.isClosed (hT N).isClosed hKT) ?_
    rw [← Subgroup.relIndex_mul_index (sup_le_sup_left (hTU N) K : S₁ ≤ K ⊔ U)]
    exact mul_ne_zero hN (index_ne_zero_of_isOpen hKU)
  obtain ⟨N', hN'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (N.isOpen'.inter hS₁) ⟨N.one_mem', S₁.one_mem⟩
  have hN'N : N'.toSubgroup ≤ N.toSubgroup := fun x hx ↦ (hN' hx).1
  have hN'S : N'.toSubgroup ≤ S₁ := fun x hx ↦ (hN' hx).2
  set J := Q N'
  have hJS : J ≤ S₁ := inf_le_left.trans hN'S
  /- `J` and `K` meet trivially. -/
  have hJK {x : G} (hxJ : x ∈ J) (hxK : x ∈ K) : x = 1 := by
    have h1 : x ∈ coreIn K N'.toSubgroup := by
      refine ⟨hxJ.1, fun y hy ↦ ?_⟩
      have hy' : y ∈ ((K ⊔ T N : Subgroup G) : Set G) := hN'S hy
      rw [coe_sup_of_conj_mem hKT] at hy'
      obtain ⟨k, hk, t, ht, rfl⟩ := hy'
      have h2 := Subgroup.mem_centralizer_iff.mp ht.2 x (hQmono hN'N hxJ)
      have h3 : k * t * x * (k * t)⁻¹ = k * x * k⁻¹ := by
        rw [mul_assoc k t x, ← h2]; group
      change k * t * x * (k * t)⁻¹ ∈ K
      rw [h3]
      exact K.mul_mem (K.mul_mem hk hxK) (K.inv_mem hk)
    have h2 : x ∈ coreIn K N'.toSubgroup ⊓ J := ⟨h1, hxJ⟩
    rwa [(hG.inf_eq_bot_iff (hL N') (hQ N')).mpr inf_le_right, Subgroup.mem_bot] at h2
  /- Every element of `K` has a power that centralizes `J`. -/
  have hpow : ∀ k ∈ K, ∃ n > 0, k ^ n ∈ Subgroup.centralizer (J : Set G) := by
    intro k hk
    obtain ⟨n, Q₂, hn⟩ := exists_inf_le (hQ N').isClosed
      (C := fun n ↦ J ⊓ Subgroup.centralizer {k ^ (n + 1)})
      (fun n ↦ (hQ N').isClosed.inter (Set.isClosed_centralizer _))
      (fun b hb ↦ by
        obtain ⟨n, hn, h⟩ := hG.exists_pow_mem (b * k * b⁻¹)
        rw [conj_pow] at h
        refine ⟨n - 1, hb, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
        rw [Nat.sub_add_cancel hn]
        have h1 : b * (k ^ n * b⁻¹ * (k ^ n)⁻¹) = 1 := by
          refine hJK (J.mul_mem hb (hSQ N' _ (S.pow_mem (hKS hk) n) _ (J.inv_mem hb))) ?_
          have := K.mul_mem h (K.inv_mem (K.pow_mem hk n))
          simpa only [mul_assoc] using this
        rw [← mul_assoc, ← mul_assoc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
        exact h1)
    have hNn := N'.isNormal'
    refine ⟨(n + 1) * N'.toSubgroup.index, Nat.mul_pos n.succ_pos
      (Nat.pos_of_ne_zero (index_ne_zero_of_isOpen N'.isOpen')), ?_⟩
    rw [pow_mul]
    refine hG.mem_centralizer_of_inf (hQ N') Q₂ (Subgroup.pow_index_mem _ _)
      (Subgroup.pow_mem _ (Subgroup.mem_centralizer_iff.mpr fun b hb ↦ ?_) _)
    exact Subgroup.mem_centralizer_singleton_iff.mp (hn hb).2
  set C := S₁ ⊓ Subgroup.centralizer (J : Set G)
  have hC : IsClosedNormalIn C S₁ := by
    refine ⟨(Subgroup.isClosed_of_isOpen _ hS₁).inter (Set.isClosed_centralizer _), inf_le_left,
      fun s hs t ht ↦ ⟨S₁.mul_mem (S₁.mul_mem hs ht.1) (S₁.inv_mem hs),
        Subgroup.mem_centralizer_iff.mpr fun c hc ↦ ?_⟩⟩
    have h2 := (show Commute _ _ from Subgroup.mem_centralizer_iff.mp ht.2 _
      (hSQ N' s⁻¹ (S.inv_mem (hS₁S hs)) c hc)).map (MulAut.conj s).toMonoidHom
    simpa [mul_assoc] using h2.eq
  have hCi : C.relIndex S₁ ≠ 0 := by
    refine hG.torsionFinite S₁ C hS₁ hC fun g hg ↦ ?_
    obtain ⟨m, hm, h⟩ := hG.exists_pow_mem g
    obtain ⟨n, hn, h'⟩ := hpow _ h
    exact ⟨m * n, Nat.mul_pos hm hn, S₁.pow_mem hg _, by rwa [pow_mul]⟩
  have hCJ : C ⊓ J = ⊥ := by
    have h1 : J ⊓ (N'.toSubgroup ⊓ Subgroup.centralizer (J : Set G)) = ⊥ :=
      (hG.inf_eq_bot_iff (hQ N') (hQ N').centralizer).mpr inf_le_right
    exact eq_bot_iff.mpr (h1 ▸ fun x hx ↦ ⟨hx.2, hx.2.1, hx.1.2⟩)
  have hJi : C.relIndex J ≠ 0 := fun h ↦ hCi (Subgroup.relIndex_eq_zero_of_le_right hJS h)
  rw [← Subgroup.inf_relIndex_right, hCJ, Subgroup.relIndex_bot_left] at hJi
  exact hG.centralizer_coreIn_ne_bot N'
    (hG.eq_bot_of_finite (hQ N') (Nat.finite_of_card_ne_zero hJi))

end MinimalCounterexample

end RelativeBurnside
