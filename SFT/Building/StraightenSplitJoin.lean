import SFT.Building.StraightenSplitChain

/-!
# Decomposition of glued surfaces, 6: the ends after the removal of the cylinders

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7
(trivial cylinders, floors).

`CylHyp.exists_dropAll` gives the gluing `Θ'` of the surface from the pieces which are not cylinders. Here we follow the points of the ends. Let `J` be an equivalence relation on `T`, `Pu` a set of points and `Tr` a set, such that two different
points of `Pu` in one component of `T` which lies in `Tr` are related by `J`. In the application `Pu` are the punctures, `Tr` the trivial cylinders, and `J` is: joined by a chain of interfaces and trivial cylinders.

* `IsEndGluing.isOpen_image`: the image of an open set on which nothing is glued is open.
* `JoinHyp`: at the ends with the constant `0` the points `Θ(e)` belong to `Pu`, and `Θ(e)`, `Θ(σ e)` are related; a set `Nt` consists of images of points which do not lie on the cylinders, and a point whose component is disjoint from `Nt` lies in `Tr`.
* **`CylHyp.exists_dropAll_join`**: this holds for `Θ'` and the new pairs, and the points which are not in the image of `Θ'` lie in `Tr`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace SFT

variable {S T E ι : Type}

/-- **The image of an open set on which nothing is glued is open.** -/
theorem IsEndGluing.isOpen_image [TopologicalSpace S] [TopologicalSpace T] [CompactSpace S] [T2Space T] {r : ℝ} {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T} (H : IsEndGluing r U 𝔇 𝔓 Θ R)
    (hr : 0 < r) (hr1 : r ≤ 1) (ht : 𝔇.IsTop 𝔓.A) (hU : IsClosed U) (hR : IsOpen R) (hΘ : ContinuousOn Θ (𝔓.dom 𝔇 r U)) {C : Set S} (hC : IsOpen C) (hCU : C ⊆ U) (hC0 : ∀ p ∈ C, ∀ e ∈ 𝔓.A, p ∈ 𝔇.D e → 𝔓.c e = 0) : IsOpen (Θ '' C) := by
  have hCd : C ⊆ 𝔓.dom 𝔇 r U := fun p hp => ⟨hCU hp, fun e he h0 hpe => absurd (hC0 p hp e he hpe) h0⟩
  -- the points at which the coordinate is not smaller than the one of the partner
  let Kc : Set S := U ∩ {q | ∀ e ∈ 𝔓.A, q ∈ 𝔇.D e → Real.sqrt ‖𝔓.c e‖ ≤ ‖𝔇.h e q‖}
  have hKc : IsClosed Kc := by
    refine hU.inter ?_
    have h1 : {q | ∀ e ∈ 𝔓.A, q ∈ 𝔇.D e → Real.sqrt ‖𝔓.c e‖ ≤ ‖𝔇.h e q‖}ᶜ = ⋃ e ∈ 𝔓.A, 𝔇.D e ∩ (fun q => ‖𝔇.h e q‖) ⁻¹' Iio (Real.sqrt ‖𝔓.c e‖) := by
      ext q; simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le, mem_iUnion, exists_prop, mem_inter_iff, mem_preimage, mem_Iio]
    rw [← isOpen_compl_iff, h1]
    exact isOpen_biUnion fun e he => (ht.cont e he).norm.isOpen_inter_preimage (ht.isOpen e he) isOpen_Iio
  have hsq : ∀ e ∈ 𝔓.A, Real.sqrt ‖𝔓.c e‖ < r := fun e he => (Real.sqrt_lt' hr).2 (H.pairs.c_lt e he)
  have hKd : Kc ⊆ 𝔓.dom 𝔇 r U := fun q hq => ⟨hq.1, fun e he h0 hqe => by
    have h1 := hq.2 e he hqe
    have h2 : 0 < Real.sqrt ‖𝔓.c e‖ := Real.sqrt_pos.2 (norm_pos_iff.2 h0)
    calc ‖𝔓.c e‖ = Real.sqrt ‖𝔓.c e‖ * Real.sqrt ‖𝔓.c e‖ := (Real.mul_self_sqrt (norm_nonneg _)).symm
      _ < r * Real.sqrt ‖𝔓.c e‖ := mul_lt_mul_of_pos_right (hsq e he) h2
      _ ≤ r * ‖𝔇.h e q‖ := mul_le_mul_of_nonneg_left h1 hr.le⟩
  have hon : ∀ q ∈ 𝔓.dom 𝔇 r U, ∃ q' ∈ Kc, Θ q' = Θ q := fun q hq => by
    by_cases h : q ∈ Kc
    · exact ⟨q, h, rfl⟩
    obtain ⟨e, he, hqe, h1⟩ : ∃ e ∈ 𝔓.A, q ∈ 𝔇.D e ∧ ‖𝔇.h e q‖ < Real.sqrt ‖𝔓.c e‖ := by
      by_contra hcon; push Not at hcon; exact h ⟨hq.1, hcon⟩
    have h0 : 𝔓.c e ≠ 0 := fun h0 => by rw [h0, norm_zero, Real.sqrt_zero] at h1; exact absurd h1 (not_lt.2 (norm_nonneg _))
    obtain ⟨q', hq', h2, h3⟩ := H.exists_partner hr1 he (hq.2 e he h0 hqe)
    have hσ := H.pairs.mem e he
    have h4 : Real.sqrt ‖𝔓.c e‖ ≤ ‖𝔇.h (𝔓.σ e) q'‖ := by
      by_contra h5
      push Not at h5
      have h6 := Real.mul_self_sqrt (norm_nonneg (𝔓.c e))
      have h7 : ‖𝔇.h e q‖ * ‖𝔇.h (𝔓.σ e) q'‖ = ‖𝔓.c e‖ := by rw [← norm_mul, h2]
      have := mul_lt_mul'' h1 h5 (norm_nonneg _) (norm_nonneg _)
      rw [h6, h7] at this; exact lt_irrefl _ this
    have hK' : q' ∈ Kc := ⟨H.discs.sub _ hσ hq', fun e' he' hqe' => by
      obtain rfl := H.discs.disj _ hσ _ he' q' hq' hqe'
      rw [H.pairs.c_σ e he]; exact h4⟩
    exact ⟨q', hK', ((H.eq_iff q hq q' (hKd hK')).2 (Or.inr ⟨e, he, h0, ⟨hqe, h1.trans (hsq e he)⟩, ⟨hq', h3⟩, h2⟩)).symm⟩
  have hcl : IsClosed (Θ '' (Kc ∩ Cᶜ)) := ((hKc.inter hC.isClosed_compl).isCompact.image_of_continuousOn (hΘ.mono fun q hq => hKd hq.1)).isClosed
  have hset : Θ '' C = R ∩ (Θ '' (Kc ∩ Cᶜ))ᶜ := by
    ext t
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(H.onto _).2 ⟨p, hCd hp, rfl⟩, ?_⟩
      rintro ⟨q, hq, h⟩
      rcases (H.eq_iff p (hCd hp) q (hKd hq.1)).1 h.symm with rfl | ⟨e, he, h0, ⟨h1, -⟩, -⟩
      · exact hq.2 hp
      · exact h0 (hC0 p hp e he h1)
    · rintro ⟨h1, h2⟩
      obtain ⟨p, hp, rfl⟩ := (H.onto t).1 h1
      obtain ⟨q, hq, h3⟩ := hon p hp
      by_cases h4 : q ∈ C
      · exact ⟨q, h4, h3⟩
      · exact absurd ⟨q, ⟨hq, h4⟩, h3⟩ h2
  rw [hset]
  exact hR.inter hcl.isOpen_compl

/-- **The ends with the constant `0`**: `pt e` is the centre of the disc at `e`. -/
structure JoinHyp (𝔇 : EndDiscs S E) (𝔓 : EndPairs E) (r : ℝ) (U : Set S) (Θ : S → T) (R : Set T) (𝒵 : CylFamily S E ι) (K : List ι) (pt : E → S) (J : T → T → Prop) (Pu Tr Nt : Set T) [TopologicalSpace T] : Prop where
  punct : ∀ e ∈ 𝔓.A, 𝔓.c e = 0 → Θ (pt e) ∈ Pu
  joined : ∀ e ∈ 𝔓.A, 𝔓.c e = 0 → J (Θ (pt e)) (Θ (pt (𝔓.σ e)))
  rep : ∀ t ∈ Nt, ∃ q ∈ 𝔓.dom 𝔇 r U, q ∉ ⋃ i ∈ K, 𝒵.C i ∧ Θ q = t
  triv : ∀ t ∈ R, Disjoint (connectedComponent t) Nt → t ∈ Tr

/-- The centres of the discs. -/
structure EndDiscs.IsCentre (𝔇 : EndDiscs S E) (A : Set E) (pt : E → S) : Prop where
  mem : ∀ e ∈ A, pt e ∈ 𝔇.D e
  zero : ∀ e ∈ A, 𝔇.h e (pt e) = 0

variable {r : ℝ} {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T} {C : Set S} {e₁ e₂ : E} {g₁ g₂ : ℂ → S} {s : ℂ} {pt : E → S}

/-- The centre of the disc at `e₁` is `g₁(0)`. -/
theorem DropHyp.g₁_zero (H : DropHyp r U 𝔇 𝔓 Θ R C e₁ e₂ g₁ g₂ s) (hc : 𝔇.IsCentre 𝔓.A pt) : g₁ 0 = pt e₁ := by
  have h : ‖s * 0‖ < 1 := by rw [mul_zero, norm_zero]; exact one_pos
  exact H.glue.discs.inj _ H.mem₁ ((H.cyl.disc₁ 0).2 h) (hc.mem _ H.mem₁) (by rw [H.cyl.val₁ 0 h, mul_zero, hc.zero _ H.mem₁])

theorem DropHyp.g₂_zero (H : DropHyp r U 𝔇 𝔓 Θ R C e₁ e₂ g₁ g₂ s) (hc : 𝔇.IsCentre 𝔓.A pt) : g₂ 0 = pt e₂ := H.symm.g₁_zero hc

/-- The point of the centre of the disc at `σ e₁` after the removal. -/
theorem DropHyp.rep_pt (H : DropHyp r U 𝔇 𝔓 Θ R C e₁ e₂ g₁ g₂ s) (hc : 𝔇.IsCentre 𝔓.A pt) :
    dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s (pt (𝔓.σ e₁)) = if 𝔓.c e₁ = 0 then pt (𝔓.σ e₁) else pt e₂ := by
  have ha := H.glue.pairs.mem _ H.mem₁
  have h2 : ¬ 𝔓.IsDeep 𝔇 r e₂ (pt (𝔓.σ e₁)) := fun h => H.a_ne_b (H.glue.discs.disj _ ha _ (H.glue.pairs.mem _ H.mem₂) _ (hc.mem _ ha) h.1)
  split_ifs with h
  · exact DropHyp.rep_not (fun h1 => h1.2.1 h) h2
  · rw [DropHyp.rep_deep₁ ⟨hc.mem _ ha, h, by rw [hc.zero _ ha, norm_zero, mul_zero]; exact norm_nonneg _⟩, hc.zero _ ha, mul_zero, zero_div, H.g₂_zero hc]

/-- The centres of the other discs are not moved. -/
theorem DropHyp.rep_pt_of_ne (H : DropHyp r U 𝔇 𝔓 Θ R C e₁ e₂ g₁ g₂ s) (hc : 𝔇.IsCentre 𝔓.A pt) {e : E} (he : e ∈ 𝔓.A) (h1 : e ≠ 𝔓.σ e₁) (h2 : e ≠ 𝔓.σ e₂) :
    dropRep 𝔓 𝔇 r e₁ e₂ g₁ g₂ s (pt e) = pt e :=
  DropHyp.rep_not (fun h => h1 (H.glue.discs.disj _ he _ (H.glue.pairs.mem _ H.mem₁) _ (hc.mem _ he) h.1)) fun h => h2 (H.glue.discs.disj _ he _ (H.glue.pairs.mem _ H.mem₂) _ (hc.mem _ he) h.1)

/-- **The representative in the domain of the first gluing**, for all cylinders of the list. -/
def repAll (𝔓 : EndPairs E) (𝔇 : EndDiscs S E) (r : ℝ) (𝒵 : CylFamily S E ι) : List ι → S → S
  | [], p => p
  | i :: l, p => dropRep 𝔓 𝔇 r (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.g₁ i) (𝒵.g₂ i) (𝒵.s i) (repAll (𝔓.drop (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.s i)) 𝔇 r 𝒵 l p)

/-- **All cylinders of the list are removed**, with the statement on the ends. The new map is `Θ ∘ repAll`. -/
theorem CylHyp.exists_dropAll_join [TopologicalSpace S] [TopologicalSpace T] [CompactSpace S] [T2Space T] [Finite E] {𝔇 : EndDiscs S E} {𝒵 : CylFamily S E ι} {up : E → Prop} {ℓ : E → ℤ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (P : (S → T) → S → Prop) (hcongr : ∀ Θ Θ' : S → T, ∀ p, Θ' =ᶠ[𝓝 p] Θ → P Θ p → P Θ' p) (hPc : ∀ Θ p, P Θ p → ContinuousAt Θ p)
    {J : T → T → Prop} (hJ : Equivalence J) {Pu Tr Nt : Set T} (hTr : ∀ t t', t ∈ Pu → t' ∈ Pu → t ≠ t' → t' ∈ connectedComponent t → t ∈ Tr → J t t') (K : List ι) :
    ∀ {U : Set S} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T},
    IsEndGluing r U 𝔇 𝔓 Θ R → CylHyp U 𝔇 𝔓 𝒵 up ℓ K → IsClopen U → IsOpen R → (∀ i ∈ K, IsClopen (𝒵.C i)) → (∀ i ∈ K, IsPreconnected (𝒵.C i)) → 𝔇.IsTop 𝔓.A → 𝔇.IsCentre 𝔓.A pt → JoinHyp 𝔇 𝔓 r U Θ R 𝒵 K pt J Pu Tr Nt →
    (∀ i ∈ K, ∀ Θ : S → T, ∀ e ∈ 𝔓.A, ∀ a : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → P Θ (𝒵.g₁ i (a * 𝔇.h e p)) → P (fun q => Θ (𝒵.g₁ i (a * 𝔇.h e q))) p) →
    (∀ i ∈ K, ∀ Θ : S → T, ∀ e ∈ 𝔓.A, ∀ a : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → P Θ (𝒵.g₂ i (a * 𝔇.h e p)) → P (fun q => Θ (𝒵.g₂ i (a * 𝔇.h e q))) p) →
    (∀ p ∈ 𝔓.dom 𝔇 r U, P Θ p) →
    ∃ (Θ' : S → T) (R' : Set T), IsEndGluing r (U \ ⋃ i ∈ K, 𝒵.C i) 𝔇 (𝔓.dropAll 𝒵 K) Θ' R' ∧
      R' ⊆ R ∧ (∀ t ∈ R, t ∉ R' → t ∈ Tr) ∧
      (∀ p ∈ 𝔓.dom 𝔇 r U, p ∉ ⋃ i ∈ K, 𝒵.C i → p ∈ (𝔓.dropAll 𝒵 K).dom 𝔇 r (U \ ⋃ i ∈ K, 𝒵.C i) ∧ Θ' p = Θ p) ∧
      (∀ p ∈ (𝔓.dropAll 𝒵 K).dom 𝔇 r (U \ ⋃ i ∈ K, 𝒵.C i), P Θ' p) ∧
      (∀ e ∈ (𝔓.dropAll 𝒵 K).A, (𝔓.dropAll 𝒵 K).c e = 0 → Θ' (pt e) ∈ Pu ∧ J (Θ' (pt e)) (Θ' (pt ((𝔓.dropAll 𝒵 K).σ e)))) ∧
      (∀ p, Θ' p = Θ (repAll 𝔓 𝔇 r 𝒵 K p)) ∧ ∀ p ∈ (𝔓.dropAll 𝒵 K).dom 𝔇 r (U \ ⋃ i ∈ K, 𝒵.C i), repAll 𝔓 𝔇 r 𝒵 K p ∈ 𝔓.dom 𝔇 r U := by
  induction K with
  | nil =>
    intro U 𝔓 Θ R H _ _ _ _ _ _ _ hj _ _ hP
    have e : U \ ⋃ i ∈ ([] : List ι), 𝒵.C i = U := by simp
    rw [e]
    exact ⟨Θ, R, H, subset_rfl, fun t h h' => absurd h h', fun p hp _ => ⟨hp, rfl⟩, hP, fun e he hc => ⟨hj.punct e he hc, hj.joined e he hc⟩, fun _ => rfl, fun _ hp => hp⟩
  | cons i K ih =>
    intro U 𝔓 Θ R H hK hU hR hC hCc ht hc hj h₁ h₂ hP
    have D := hK.dropHyp H hr hr1
    have hi : i ∈ i :: K := List.mem_cons_self
    have hKi : ∀ j ∈ K, j ∈ i :: K := fun j hj => List.mem_cons_of_mem _ hj
    set e₁ := 𝒵.e₁ i with he₁
    set e₂ := 𝒵.e₂ i with he₂
    set Θ₁ : S → T := fun p => Θ (dropRep 𝔓 𝔇 r e₁ e₂ (𝒵.g₁ i) (𝒵.g₂ i) (𝒵.s i) p) with hΘ₁
    -- the values at the centres
    have va : Θ₁ (pt (𝔓.σ e₁)) = if 𝔓.c e₁ = 0 then Θ (pt (𝔓.σ e₁)) else Θ (pt e₂) := by
      rw [hΘ₁]; simp only []; rw [D.rep_pt hc]; split_ifs <;> rfl
    have vb : Θ₁ (pt (𝔓.σ e₂)) = if 𝔓.c e₂ = 0 then Θ (pt (𝔓.σ e₂)) else Θ (pt e₁) := by
      rw [hΘ₁]; simp only []; rw [← D.rep_symm, D.symm.rep_pt hc]; split_ifs <;> rfl
    have ma := H.pairs.mem _ D.mem₁
    have mb := H.pairs.mem _ D.mem₂
    have ca := H.pairs.c_σ _ D.mem₁
    have cb := H.pairs.c_σ _ D.mem₂
    -- the image of a cylinder on which nothing is glued is a component
    have hzero : 𝔓.c e₁ = 0 → 𝔓.c e₂ = 0 → ∀ p ∈ 𝒵.C i, ∀ e ∈ 𝔓.A, p ∈ 𝔇.D e → 𝔓.c e = 0 := fun z1 z2 p hp e he hpe => by
      rcases D.mem_C hp he hpe with h | h <;> subst h <;> assumption
    have hsub : 𝔓.c e₁ = 0 → 𝔓.c e₂ = 0 → 𝒵.C i ⊆ 𝔓.dom 𝔇 r U := fun z1 z2 p hp => ⟨D.sub hp, fun e he hce hpe => absurd (hzero z1 z2 p hp e he hpe) hce⟩
    have hcon : ContinuousOn Θ (𝔓.dom 𝔇 r U) := fun p hp => (hPc _ _ (hP p hp)).continuousWithinAt
    have hclop : 𝔓.c e₁ = 0 → 𝔓.c e₂ = 0 → IsClopen (Θ '' 𝒵.C i) := fun z1 z2 =>
      ⟨((hC i hi).1.isCompact.image_of_continuousOn (hcon.mono (hsub z1 z2))).isClosed, H.isOpen_image hr hr1 ht hU.1 hR hcon (hC i hi).2 D.sub (hzero z1 z2)⟩
    have htriv : 𝔓.c e₁ = 0 → 𝔓.c e₂ = 0 → ∀ p ∈ 𝒵.C i, Θ p ∈ Tr := fun z1 z2 p hp => by
      refine hj.triv _ ((H.onto _).2 ⟨p, hsub z1 z2 hp, rfl⟩) (disjoint_left.2 fun t ht1 ht2 => ?_)
      obtain ⟨p', hp', rfl⟩ := (hclop z1 z2).connectedComponent_subset (mem_image_of_mem Θ hp) ht1
      obtain ⟨q, hq, hqC, h⟩ := hj.rep _ ht2
      rcases (H.eq_iff p' (hsub z1 z2 hp') q hq).1 h.symm with rfl | ⟨e, he, h0, ⟨h1, -⟩, -⟩
      · exact hqC (mem_biUnion hi hp')
      · exact h0 (hzero z1 z2 p' hp' e he h1)
    -- the cylinder joins its ends if nothing is glued
    have hmid : 𝔓.c e₁ = 0 → 𝔓.c e₂ = 0 → J (Θ (pt e₁)) (Θ (pt e₂)) := fun z1 z2 => by
      have m1 : pt e₁ ∈ 𝒵.C i := D.cyl.sub₁ (hc.mem _ D.mem₁)
      have m2 : pt e₂ ∈ 𝒵.C i := D.cyl.sub₂ (hc.mem _ D.mem₂)
      have hne : pt e₁ ≠ pt e₂ := fun h => D.ne (H.discs.disj _ D.mem₁ _ D.mem₂ _ (hc.mem _ D.mem₁) (h ▸ hc.mem _ D.mem₂))
      refine hTr _ _ (hj.punct _ D.mem₁ z1) (hj.punct _ D.mem₂ z2) (fun h => hne ((D.eq_iff_C (hsub z1 z2 m1) (hsub z1 z2 m2) m1 m2).1 h)) ?_ (htriv z1 z2 _ m1)
      exact ((hCc i hi).image Θ (hcon.mono (hsub z1 z2))).subset_connectedComponent (mem_image_of_mem _ m1) (mem_image_of_mem _ m2)
    -- the new pair
    have hnew : 𝔓.c e₁ * 𝔓.c e₂ / 𝒵.s i ^ 2 = 0 → Θ₁ (pt (𝔓.σ e₁)) ∈ Pu ∧ Θ₁ (pt (𝔓.σ e₂)) ∈ Pu ∧ J (Θ₁ (pt (𝔓.σ e₁))) (Θ₁ (pt (𝔓.σ e₂))) := fun h => by
      have h0 : 𝔓.c e₁ = 0 ∨ 𝔓.c e₂ = 0 := by
        rcases div_eq_zero_iff.1 h with h | h
        · exact mul_eq_zero.1 h
        · exact absurd h (pow_ne_zero 2 D.s_ne)
      have j1 := hj.joined _ D.mem₁
      have j2 := hj.joined _ D.mem₂
      rw [va, vb]
      by_cases z1 : 𝔓.c e₁ = 0 <;> by_cases z2 : 𝔓.c e₂ = 0
      · rw [if_pos z1, if_pos z2]
        exact ⟨hj.punct _ ma (ca.trans z1), hj.punct _ mb (cb.trans z2), hJ.trans (hJ.symm (j1 z1)) (hJ.trans (hmid z1 z2) (j2 z2))⟩
      · rw [if_pos z1, if_neg z2]
        exact ⟨hj.punct _ ma (ca.trans z1), hj.punct _ D.mem₁ z1, hJ.symm (j1 z1)⟩
      · rw [if_neg z1, if_pos z2]
        exact ⟨hj.punct _ D.mem₂ z2, hj.punct _ mb (cb.trans z2), j2 z2⟩
      · exact absurd h0 (not_or.2 ⟨z1, z2⟩)
    have hother : ∀ e ∈ 𝔓.A, e ≠ 𝔓.σ e₁ → e ≠ 𝔓.σ e₂ → Θ₁ (pt e) = Θ (pt e) := fun e he h1 h2 => congrArg Θ (D.rep_pt_of_ne hc he h1 h2)
    have hun : ∀ p, p ∉ ⋃ j ∈ i :: K, 𝒵.C j → p ∉ 𝒵.C i ∧ p ∉ ⋃ j ∈ K, 𝒵.C j := fun p hp => by
      simpa only [List.mem_cons, iUnion_iUnion_eq_or_left, mem_union, not_or] using hp
    have hj' : JoinHyp 𝔇 (𝔓.drop e₁ e₂ (𝒵.s i)) r (U \ 𝒵.C i) Θ₁ {t ∈ R | 𝔓.c e₁ = 0 → 𝔓.c e₂ = 0 → t ∉ Θ '' (𝒵.C i ∩ 𝔓.dom 𝔇 r U)} 𝒵 K pt J Pu Tr Nt := by
      have key : ∀ e ∈ (𝔓.drop e₁ e₂ (𝒵.s i)).A, (𝔓.drop e₁ e₂ (𝒵.s i)).c e = 0 → Θ₁ (pt e) ∈ Pu ∧ J (Θ₁ (pt e)) (Θ₁ (pt ((𝔓.drop e₁ e₂ (𝒵.s i)).σ e))) := fun e he hce => by
        by_cases h1 : e = 𝔓.σ e₁
        · subst h1; rw [D.c_a] at hce; rw [D.σ_a]; exact ⟨(hnew hce).1, (hnew hce).2.2⟩
        by_cases h2 : e = 𝔓.σ e₂
        · subst h2; rw [D.c_b] at hce; rw [D.σ_b]; exact ⟨(hnew hce).2.1, hJ.symm (hnew hce).2.2⟩
        rw [DropHyp.c_of_ne h1 h2] at hce
        obtain ⟨m1, m2, m3⟩ := D.σ_mem_of_ne he h1 h2
        rw [DropHyp.σ_of_ne h1 h2, hother e he.1 h1 h2, hother _ m1.1 m2 m3]
        exact ⟨hj.punct e he.1 hce, hj.joined e he.1 hce⟩
      refine ⟨fun e he hce => (key e he hce).1, fun e he hce => (key e he hce).2, fun t ht => ?_, fun t ht => hj.triv t ht.1⟩
      obtain ⟨q, hq, hqC, h⟩ := hj.rep t ht
      obtain ⟨b1, b2⟩ := hun q hqC
      exact ⟨q, (D.mem_drop hq b1).1, b2, (D.drop_eq hq b1).trans h⟩
    have hR' : IsOpen {t ∈ R | 𝔓.c e₁ = 0 → 𝔓.c e₂ = 0 → t ∉ Θ '' (𝒵.C i ∩ 𝔓.dom 𝔇 r U)} := by
      by_cases z : 𝔓.c e₁ = 0 ∧ 𝔓.c e₂ = 0
      · have e1 : {t ∈ R | 𝔓.c e₁ = 0 → 𝔓.c e₂ = 0 → t ∉ Θ '' (𝒵.C i ∩ 𝔓.dom 𝔇 r U)} = R ∩ (Θ '' 𝒵.C i)ᶜ := by
          ext t; rw [inter_eq_left.2 (hsub z.1 z.2)]; exact and_congr_right fun _ => ⟨fun h => h z.1 z.2, fun h _ _ => h⟩
        rw [e1]; exact hR.inter (hclop z.1 z.2).1.isOpen_compl
      · have e1 : {t ∈ R | 𝔓.c e₁ = 0 → 𝔓.c e₂ = 0 → t ∉ Θ '' (𝒵.C i ∩ 𝔓.dom 𝔇 r U)} = R := by
          ext t; exact and_iff_left fun h1 h2 => absurd ⟨h1, h2⟩ z
        rw [e1]; exact hR
    obtain ⟨Θ', R', a1, a3, a4, a5, a6, a7, a8, a9⟩ := ih D.isEndGluing (hK.tail H hr hr1) (IsClopen.diff hU (hC i hi)) hR' (fun j hj => hC j (hKi j hj)) (fun j hj => hCc j (hKi j hj))
      ⟨fun e he => ht.isOpen e he.1, fun e he => ht.isClosed e he.1, fun e he => ht.cont e he.1⟩ ⟨fun e he => hc.mem e he.1, fun e he => hc.zero e he.1⟩ hj'
      (fun j hj Θ e he => h₁ j (hKi j hj) Θ e he.1) (fun j hj Θ e he => h₂ j (hKi j hj) Θ e he.1)
      (D.local hU.2 (hC i hi).1 ht P hcongr (h₁ i hi) (h₂ i hi) hP)
    have eU : U \ ⋃ j ∈ i :: K, 𝒵.C j = (U \ 𝒵.C i) \ ⋃ j ∈ K, 𝒵.C j := by
      ext p; simp only [List.mem_cons, iUnion_iUnion_eq_or_left, Set.mem_sdiff, mem_union, not_or, and_assoc]
    rw [eU]
    refine ⟨Θ', R', a1, fun t h => (a3 h).1, fun t h h' => ?_, fun p hp hpC => ?_, a6, a7, a8, fun p hp => D.rep_mem (a9 p hp)⟩
    · by_cases h3 : 𝔓.c e₁ = 0 → 𝔓.c e₂ = 0 → t ∉ Θ '' (𝒵.C i ∩ 𝔓.dom 𝔇 r U)
      · exact a4 t ⟨h, h3⟩ h'
      · push Not at h3
        obtain ⟨z1, z2, p, hp, rfl⟩ := h3
        exact htriv z1 z2 p hp.1
    · obtain ⟨b1, b2⟩ := hun p hpC
      obtain ⟨b3, b4⟩ := a5 p (D.mem_drop hp b1).1 b2
      exact ⟨b3, b4.trans (D.drop_eq hp b1)⟩

end SFT
