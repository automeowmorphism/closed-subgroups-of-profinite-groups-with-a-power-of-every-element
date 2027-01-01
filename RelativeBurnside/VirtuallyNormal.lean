module

public import RelativeBurnside.DirectedUnion

/-! # Virtually normal subgroups -/

@[expose] public section

open Pointwise

namespace RelativeBurnside

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A closed subgroup `H` of `U` that is normal in `U`. -/
structure IsClosedNormalIn (H U : Subgroup G) : Prop where
  isClosed : IsClosed (H : Set G)
  le : H ≤ U
  conj_mem : ∀ u ∈ U, ∀ h ∈ H, u * h * u⁻¹ ∈ H

/-- Every torsion quotient of an open subgroup of `G` by a closed normal subgroup is finite. -/
def TorsionFinite (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U N : Subgroup G, IsOpen (U : Set G) → IsClosedNormalIn N U →
    (∀ g ∈ U, ∃ n > 0, g ^ n ∈ N) → N.relIndex U ≠ 0

theorem TorsionFinite.index_ne_zero (hZ : TorsionFinite G) (N : Subgroup G) (hN : N.Normal)
    (hNc : IsClosed (N : Set G)) (h : ∀ g, ∃ n > 0, g ^ n ∈ N) : N.index ≠ 0 := by
  rw [← Subgroup.relIndex_top_right]
  exact hZ ⊤ N isOpen_univ ⟨hNc, le_top, fun u _ n hn ↦ hN.conj_mem n hn u⟩ fun g _ ↦ h g

theorem TorsionFinite.quotient (hZ : TorsionFinite G) (M : Subgroup G) [M.Normal] :
    TorsionFinite (G ⧸ M) := by
  intro U N hU hN h
  have h1 := hZ (U.comap (QuotientGroup.mk' M)) (N.comap (QuotientGroup.mk' M))
    (hU.preimage QuotientGroup.continuous_mk)
    ⟨hN.isClosed.preimage QuotientGroup.continuous_mk, Subgroup.comap_mono hN.le,
      fun u hu n hn ↦ by
        simp only [Subgroup.mem_comap, map_mul, map_inv] at *
        exact hN.conj_mem _ hu _ hn⟩
    fun g hg ↦ by simpa using h _ hg
  rwa [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective
    (QuotientGroup.mk'_surjective M)] at h1

theorem TorsionFinite.subgroup [IsTopologicalGroup G] (hZ : TorsionFinite G) {S : Subgroup G}
    (hS : IsOpen (S : Set G)) : TorsionFinite S := by
  intro U N hU hN h
  have hSc := Subgroup.isClosed_of_isOpen _ hS
  have h1 := hZ (U.map S.subtype) (N.map S.subtype) (hS.isOpenMap_subtype_val _ hU)
    ⟨hSc.isClosedMap_subtype_val _ hN.isClosed, Subgroup.map_mono hN.le, by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨n, hn, rfl⟩
      exact ⟨_, hN.conj_mem u hu n hn, rfl⟩⟩
    (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨n, hn, hun⟩ := h u hu
      exact ⟨n, hn, _, hun, rfl⟩)
  rwa [← Subgroup.relIndex_comap,
    Subgroup.comap_map_eq_self_of_injective S.subtype_injective] at h1

omit [TopologicalSpace G] in
theorem coe_sup_of_conj_mem {K T : Subgroup G} (h : ∀ k ∈ K, ∀ t ∈ T, k * t * k⁻¹ ∈ T) :
    ((K ⊔ T : Subgroup G) : Set G) = K * T :=
  Subgroup.coe_mul_of_left_le_normalizer_right K T fun k hk ↦ Subgroup.mem_normalizer_iff.mpr
    fun t ↦ ⟨h k hk t, fun ht ↦ by simpa [mul_assoc] using h _ (K.inv_mem hk) _ ht⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

theorem isClosed_sup {K T : Subgroup G} (hK : IsClosed (K : Set G)) (hT : IsClosed (T : Set G))
    (h : ∀ k ∈ K, ∀ t ∈ T, k * t * k⁻¹ ∈ T) : IsClosed ((K ⊔ T : Subgroup G) : Set G) := by
  rw [coe_sup_of_conj_mem h]
  exact (hK.isCompact.mul hT.isCompact).isClosed

omit [CompactSpace G] [T2Space G] in
theorem isOpen_of_index_ne_zero {H : Subgroup G} (hH : IsClosed (H : Set G))
    (h : H.index ≠ 0) : IsOpen (H : Set G) :=
  have : H.FiniteIndex := ⟨h⟩
  Subgroup.isOpen_of_isClosed_of_finiteIndex _ hH

omit [T2Space G] in
theorem index_ne_zero_of_isOpen {H : Subgroup G} (hH : IsOpen (H : Set G)) : H.index ≠ 0 :=
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hH
  Subgroup.index_ne_zero_of_finite

variable [TotallyDisconnectedSpace G]

/-- `exists_index_ne_zero` inside an open subgroup `S`. -/
theorem exists_relIndex_ne_zero (hZ : TorsionFinite G) {S K : Subgroup G}
    (hS : IsOpen (S : Set G)) (hKc : IsClosed (K : Set G)) (hKS : K ≤ S)
    (hK : ∀ g, ∃ n > 0, g ^ n ∈ K) {ι : Type*} [Nonempty ι] {T : ι → Subgroup G}
    (hT : ∀ i, IsClosedNormalIn (T i) S) (hdir : Directed (· ≤ ·) T)
    (hdense : S ≤ (K ⊔ ⨆ i, T i).topologicalClosure) : ∃ i, (K ⊔ T i).relIndex S ≠ 0 := by
  have : CompactSpace S :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hS).isCompact
  obtain ⟨i, hi⟩ := exists_index_ne_zero (G := S) (hZ.subgroup hS).index_ne_zero
    (K := K.subgroupOf S) (hKc.preimage continuous_subtype_val)
    (fun g ↦ by simpa [Subgroup.mem_subgroupOf] using hK g) (T := fun i ↦ (T i).subgroupOf S)
    (fun i ↦ ⟨fun n hn g ↦ (hT i).conj_mem g g.2 n hn⟩)
    (fun i ↦ (hT i).isClosed.preimage continuous_subtype_val)
    (fun i j ↦ (hdir i j).imp fun l hl ↦ ⟨Subgroup.comap_mono hl.1, Subgroup.comap_mono hl.2⟩)
    (by
      set X := K.subgroupOf S ⊔ ⨆ i, (T i).subgroupOf S
      have hX : K ⊔ ⨆ i, T i ≤ X.map S.subtype := by
        refine sup_le ?_ (iSup_le fun i ↦ ?_)
        · rw [← Subgroup.map_subgroupOf_eq_of_le hKS]
          exact Subgroup.map_mono le_sup_left
        · rw [← Subgroup.map_subgroupOf_eq_of_le (hT i).le]
          exact Subgroup.map_mono ((le_iSup (fun i ↦ (T i).subgroupOf S) i).trans le_sup_right)
      refine (Subgroup.eq_top_iff' _).mpr fun s ↦ ?_
      change s ∈ closure (X : Set S)
      rw [closure_subtype]
      exact closure_mono hX (hdense s.2))
  refine ⟨i, fun h ↦ hi ?_⟩
  rw [← Subgroup.subgroupOf_sup hKS (hT i).le]
  exact h

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
/-- If `[y, a]` commutes with `y` and has order dividing `e`, then `y ^ e` commutes with `a`. -/
theorem commute_pow_of_commutator {y a : G} {e : ℕ} (h1 : Commute (y * a * y⁻¹ * a⁻¹) y)
    (h2 : (y * a * y⁻¹ * a⁻¹) ^ e = 1) : Commute (y ^ e) a := by
  set c := y * a * y⁻¹ * a⁻¹ with hc
  have h3 : y * a * y⁻¹ = c * a := by rw [hc]; group
  clear_value c
  have key (j : ℕ) : y ^ j * a * (y ^ j)⁻¹ = c ^ j * a := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc y ^ (j + 1) * a * (y ^ (j + 1))⁻¹ = y * (y ^ j * a * (y ^ j)⁻¹) * y⁻¹ := by
            rw [pow_succ']; group
        _ = (y * c ^ j * y⁻¹) * (y * a * y⁻¹) := by rw [ih]; group
        _ = c ^ (j + 1) * a := by
            rw [(h1.symm.pow_right j).eq, mul_inv_cancel_right, h3, pow_succ, mul_assoc]
  have := key e
  rw [h2, one_mul, mul_inv_eq_iff_eq_mul] at this
  exact this

/-- If some power of every element lies in `K`, and `K` has an abelian closed normal complement,
then `K` has finite index. -/
theorem index_ne_zero_of_abelian (hZ : TorsionFinite G) {K A : Subgroup G}
    (hKc : IsClosed (K : Set G)) (hK : ∀ g, ∃ n > 0, g ^ n ∈ K) (hA : A.Normal)
    (hAc : IsClosed (A : Set G)) (hcomm : ∀ a ∈ A, ∀ b ∈ A, Commute a b) (hinf : K ⊓ A = ⊥)
    (hsup : K ⊔ A = ⊤) : K.index ≠ 0 := by
  have hbot {x : G} (h1 : x ∈ K) (h2 : x ∈ A) : x = 1 := by
    have : x ∈ K ⊓ A := ⟨h1, h2⟩
    rwa [hinf, Subgroup.mem_bot] at this
  /- An open subgroup of `A` has finite exponent. -/
  obtain ⟨e, Q₁, he⟩ := exists_inf_le hAc
    (C := fun n ↦
      { carrier := {a | a ∈ A ∧ a ^ (n + 1) = 1}
        one_mem' := ⟨A.one_mem, one_pow _⟩
        mul_mem' := fun {a b} ha hb ↦ ⟨A.mul_mem ha.1 hb.1, by
          rw [(hcomm a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
        inv_mem' := fun {a} ha ↦ ⟨A.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ })
    (fun n ↦ hAc.inter (isClosed_eq (continuous_pow (n + 1)) continuous_const))
    (fun a ha ↦ by
      obtain ⟨n, hn, h⟩ := hK a
      exact ⟨n - 1, ha, by rw [Nat.sub_add_cancel hn]; exact hbot h (A.pow_mem ha n)⟩)
  set C : Subgroup G := K ⊓ Subgroup.centralizer (A : Set G) with hC
  have hCn : C.Normal := by
    refine ⟨fun c hc g ↦ ?_⟩
    have hg : g ∈ K ⊔ A := hsup ▸ Subgroup.mem_top g
    obtain ⟨k, hk, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    have h1 : a * c * a⁻¹ = c := by
      rw [Subgroup.mem_centralizer_iff.mp hc.2 a ha, mul_inv_cancel_right]
    have h2 : k * a * c * (k * a)⁻¹ = k * c * k⁻¹ := by
      rw [show k * a * c * (k * a)⁻¹ = k * (a * c * a⁻¹) * k⁻¹ by group, h1]
    rw [h2]
    refine ⟨K.mul_mem (K.mul_mem hk hc.1) (K.inv_mem hk),
      Subgroup.mem_centralizer_iff.mpr fun b hb ↦ ?_⟩
    have h3 := Subgroup.mem_centralizer_iff.mp hc.2 _ (hA.conj_mem b hb k⁻¹)
    calc b * (k * c * k⁻¹) = k * (k⁻¹ * b * k⁻¹⁻¹ * c) * k⁻¹ := by group
      _ = k * c * k⁻¹ * b := by rw [h3]; group
  have hCc : IsClosed (C : Set G) := hKc.inter (Set.isClosed_centralizer _)
  refine fun h0 ↦ hZ.index_ne_zero C hCn hCc (fun g ↦ ?_)
    (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le inf_le_left))
  obtain ⟨m, hm, hk⟩ := hK g
  set k := g ^ m
  /- Some power of `k` centralizes an open subgroup of `A`. -/
  obtain ⟨n, Q₂, hn⟩ := exists_inf_le hAc
    (C := fun n ↦ A ⊓ Subgroup.centralizer {k ^ (n + 1)})
    (fun n ↦ hAc.inter (Set.isClosed_centralizer _))
    (fun b hb ↦ by
      obtain ⟨n, hn, h⟩ := hK (b * k * b⁻¹)
      rw [conj_pow] at h
      refine ⟨n - 1, hb, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
      rw [Nat.sub_add_cancel hn]
      have h1 : b * (k ^ n * b⁻¹ * (k ^ n)⁻¹) = 1 := by
        refine hbot ?_ (A.mul_mem hb (hA.conj_mem _ (A.inv_mem hb) _))
        have := K.mul_mem h (K.inv_mem (K.pow_mem hk n))
        simpa only [mul_assoc] using this
      rw [← mul_assoc, ← mul_assoc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
      exact h1)
  set y := k ^ ((n + 1) * (Q₁ ⊓ Q₂).toSubgroup.index) with hy
  have hyQ : y ∈ (Q₁ ⊓ Q₂).toSubgroup := by
    rw [hy, mul_comm, pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.pow_index_mem _ k) _
  have hpos : 0 < (Q₁ ⊓ Q₂).toSubgroup.index :=
    Nat.pos_of_ne_zero (index_ne_zero_of_isOpen (Q₁ ⊓ Q₂).isOpen')
  refine ⟨m * ((n + 1) * (Q₁ ⊓ Q₂).toSubgroup.index * (e + 1)), by positivity, ?_⟩
  rw [pow_mul, pow_mul]
  change y ^ (e + 1) ∈ C
  refine ⟨K.pow_mem (K.pow_mem hk _) _, Subgroup.mem_centralizer_iff.mpr fun a ha ↦ ?_⟩
  have hcA : y * a * y⁻¹ * a⁻¹ ∈ A := A.mul_mem (hA.conj_mem a ha y) (A.inv_mem ha)
  have hcQ : y * a * y⁻¹ * a⁻¹ ∈ (Q₁ ⊓ Q₂).toSubgroup := by
    rw [mul_assoc, mul_assoc]
    exact Subgroup.mul_mem _ hyQ (by
      rw [← mul_assoc]; exact (Q₁ ⊓ Q₂).isNormal'.conj_mem _ (Subgroup.inv_mem _ hyQ) a)
  refine (commute_pow_of_commutator ?_ (he ⟨hcA, hcQ.1⟩).2).symm.eq
  have h1 := Subgroup.mem_centralizer_singleton_iff.mp (hn ⟨hcA, hcQ.2⟩).2
  have h2 : y = (k ^ (n + 1)) ^ (Q₁ ⊓ Q₂).toSubgroup.index := by rw [hy, pow_mul]
  nth_rw 3 [h2]
  exact Commute.pow_right h1 _

omit [T2Space G] in
/-- `index_ne_zero_of_abelian` without the assumption that `K` and `A` meet trivially. -/
theorem index_ne_zero_of_abelian' (hZ : TorsionFinite G) {K A : Subgroup G}
    (hKc : IsClosed (K : Set G)) (hK : ∀ g, ∃ n > 0, g ^ n ∈ K) (hA : A.Normal)
    (hAc : IsClosed (A : Set G)) (hcomm : ∀ a ∈ A, ∀ b ∈ A, Commute a b)
    (hsup : K ⊔ A = ⊤) : K.index ≠ 0 := by
  have hI : (K ⊓ A).Normal := by
    refine ⟨fun c hc g ↦ ?_⟩
    have hg : g ∈ K ⊔ A := hsup ▸ Subgroup.mem_top g
    obtain ⟨k, hk, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    have h1 : a * c * a⁻¹ = c := by rw [(hcomm a ha c hc.2).eq, mul_inv_cancel_right]
    rw [show k * a * c * (k * a)⁻¹ = k * (a * c * a⁻¹) * k⁻¹ by group, h1]
    exact ⟨K.mul_mem (K.mul_mem hk hc.1) (K.inv_mem hk), hA.conj_mem c hc.2 k⟩
  have hIc : IsClosed ((K ⊓ A : Subgroup G) : Set G) := hKc.inter hAc
  set f := QuotientGroup.mk' (K ⊓ A)
  have hf : Continuous f := QuotientGroup.continuous_mk
  have hfs : Function.Surjective f := QuotientGroup.mk'_surjective _
  have hcomap : (K.map f).comap f = K := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left]; exact inf_le_left
  rw [← hcomap, Subgroup.index_comap_of_surjective _ hfs]
  refine index_ne_zero_of_abelian (hZ.quotient _) (A := A.map f)
    (hKc.isCompact.image hf).isClosed (fun x ↦ ?_) (hA.map f hfs)
    (hAc.isCompact.image hf).isClosed ?_ ?_ ?_
  · obtain ⟨g, rfl⟩ := hfs x
    obtain ⟨n, hn, h⟩ := hK g
    exact ⟨n, hn, _, h, map_pow f g n⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hcomm a ha b hb).map f
  · rw [eq_bot_iff]
    rintro _ ⟨⟨k, hk, rfl⟩, ⟨a, ha, h⟩⟩
    refine (QuotientGroup.eq_one_iff k).mpr ⟨hk, ?_⟩
    have h1 : a⁻¹ * k ∈ K ⊓ A := QuotientGroup.eq.mp h
    exact (A.mul_mem_cancel_left (A.inv_mem ha)).mp h1.2
  · rw [← Subgroup.map_sup, hsup, Subgroup.map_top_of_surjective f hfs]

/-- An infinite index closed subgroup `K` meeting the assumptions of the main theorem, such that
every nontrivial closed normal subgroup generates an open subgroup together with `K`. -/
structure MinimalCounterexample (K : Subgroup G) : Prop where
  torsionFinite : TorsionFinite G
  isClosed : IsClosed (K : Set G)
  exists_pow_mem : ∀ g, ∃ n > 0, g ^ n ∈ K
  index_eq_zero : K.index = 0
  index_sup_ne_zero : ∀ M : Subgroup G, M.Normal → IsClosed (M : Set G) → M ≠ ⊥ →
    (K ⊔ M).index ≠ 0

namespace MinimalCounterexample

variable {K : Subgroup G} (hG : MinimalCounterexample K)
include hG

/-- There is no nontrivial abelian closed normal subgroup. -/
theorem eq_bot_of_abelian {A : Subgroup G} (hA : A.Normal) (hAc : IsClosed (A : Set G))
    (hcomm : ∀ a ∈ A, ∀ b ∈ A, Commute a b) : A = ⊥ := by
  by_contra hne
  have hi := hG.index_sup_ne_zero A hA hAc hne
  set H := K ⊔ A
  have hHc : IsClosed (H : Set G) := isClosed_sup hG.isClosed hAc fun k _ a ha ↦
    hA.conj_mem a ha k
  have hHo : IsOpen (H : Set G) := isOpen_of_index_ne_zero hHc hi
  have : CompactSpace H := isCompact_iff_compactSpace.mp hHc.isCompact
  have h1 : (K.subgroupOf H).index ≠ 0 :=
    index_ne_zero_of_abelian' (hG.torsionFinite.subgroup hHo) (A := A.subgroupOf H)
      (hG.isClosed.preimage continuous_subtype_val)
      (fun g ↦ by simpa [Subgroup.mem_subgroupOf] using hG.exists_pow_mem g)
      (hA.subgroupOf H) (hAc.preimage continuous_subtype_val)
      (fun a ha b hb ↦ Subtype.ext (hcomm a ha b hb))
      (by rw [← Subgroup.subgroupOf_sup le_sup_left le_sup_right, Subgroup.subgroupOf_self])
  have h2 := Subgroup.relIndex_mul_index (le_sup_left : K ≤ H)
  rw [hG.index_eq_zero] at h2
  exact (mul_ne_zero h1 hi) h2

/-- A finite subgroup whose normalizer contains an open normal subgroup is trivial. -/
theorem eq_bot_of_finite {H : Subgroup G} {N : OpenNormalSubgroup G}
    (hH : IsClosedNormalIn H N.toSubgroup) (hfin : Finite H) : H = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  by_contra hf1
  /- The centralizer of `f` contains an open normal subgroup `Q`. -/
  obtain ⟨Q, hQ⟩ : ∃ Q : OpenNormalSubgroup G, ∀ q ∈ Q, q * f * q⁻¹ = f := by
    have hfinite : (H : Set G).Finite := Set.toFinite _
    have ho : IsOpen ((N : Set G) ∩ (fun q ↦ q * f * q⁻¹) ⁻¹' ((H : Set G) \ {f})ᶜ) :=
      N.isOpen'.inter ((hfinite.subset Set.sdiff_subset).isClosed.isOpen_compl.preimage
        (by fun_prop))
    obtain ⟨Q, hQ⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho
      ⟨N.one_mem', by simp⟩
    refine ⟨Q, fun q hq ↦ ?_⟩
    by_contra h
    exact (hQ hq).2 ⟨hH.conj_mem q (hQ hq).1 f hf, h⟩
  set M := (Subgroup.normalClosure {f}).topologicalClosure with hM
  have hMn : M.Normal := Subgroup.is_normal_topologicalClosure _
  have hMc : IsClosed (M : Set G) := Subgroup.isClosed_topologicalClosure _
  have hfM : f ∈ M := Subgroup.le_topologicalClosure _
    (Subgroup.subset_normalClosure (Set.mem_singleton f))
  have hcent : M ≤ Subgroup.centralizer (Q : Set G) := by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.closure_le _ |>.mpr ?_)
      (Set.isClosed_centralizer _)
    intro x hx
    obtain ⟨f', hf', h⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨c, rfl⟩ := isConj_iff.mp h
    rw [Set.mem_singleton_iff.mp hf']
    refine Subgroup.mem_centralizer_iff.mpr fun q hq ↦ ?_
    have h1 := hQ _ (Q.isNormal'.conj_mem q hq c⁻¹)
    rw [mul_inv_eq_iff_eq_mul] at h1
    calc q * (c * f * c⁻¹) = c * (c⁻¹ * q * c⁻¹⁻¹ * f) * c⁻¹ := by group
      _ = _ := by rw [h1]; group
  have hbot : M ⊓ Q.toSubgroup = ⊥ := by
    have := Q.isNormal'
    refine hG.eq_bot_of_abelian (Subgroup.normal_inf_normal _ _)
      (hMc.inter (Subgroup.isClosed_of_isOpen _ Q.isOpen')) fun a ha b hb ↦ ?_
    exact (Subgroup.mem_centralizer_iff.mp (hcent ha.1) b hb.2).symm
  have hMfin : Q.toSubgroup.relIndex M ≠ 0 :=
    fun h ↦ index_ne_zero_of_isOpen Q.isOpen' (Subgroup.index_eq_zero_of_relIndex_eq_zero h)
  rw [← Subgroup.inf_relIndex_left, hbot, Subgroup.relIndex_bot_left] at hMfin
  have hMfin' : Finite M := Nat.finite_of_card_ne_zero hMfin
  have h1 := hG.index_sup_ne_zero M hMn hMc fun h ↦ hf1 (by rwa [h] at hfM)
  have h2 := Subgroup.relIndex_mul_index (le_sup_left : K ≤ K ⊔ M)
  rw [hG.index_eq_zero] at h2
  refine (mul_ne_zero ?_ h1) h2
  have : Finite (↥(K ⊔ M) ⧸ K.subgroupOf (K ⊔ M)) := by
    refine Finite.of_surjective (fun m : M ↦ QuotientGroup.mk ⟨m, Subgroup.mem_sup_right m.2⟩) ?_
    rintro ⟨x, hx⟩
    obtain ⟨m, hm, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (sup_comm K M ▸ hx)
    refine ⟨⟨m, hm⟩, QuotientGroup.eq.mpr ?_⟩
    simpa [Subgroup.mem_subgroupOf] using hk
  exact Subgroup.index_ne_zero_of_finite

theorem inf_ne_bot {H : Subgroup G} {N : OpenNormalSubgroup G}
    (hH : IsClosedNormalIn H N.toSubgroup) (hne : H ≠ ⊥) (Q : OpenNormalSubgroup G) :
    H ⊓ Q.toSubgroup ≠ ⊥ := by
  intro hbot
  have h1 : Q.toSubgroup.relIndex H ≠ 0 :=
    fun h ↦ index_ne_zero_of_isOpen Q.isOpen' (Subgroup.index_eq_zero_of_relIndex_eq_zero h)
  rw [← Subgroup.inf_relIndex_left, hbot, Subgroup.relIndex_bot_left] at h1
  exact hne (hG.eq_bot_of_finite hH (Nat.finite_of_card_ne_zero h1))

end MinimalCounterexample

end RelativeBurnside
